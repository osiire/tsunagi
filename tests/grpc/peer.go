// The other side of the comparison: a server and a client with grpc-go. See `real.py`.
//
//	peer serve PORT [CERT KEY]
//	peer call HOST:PORT [CA]
package main

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"net"
	"os"
	"sync"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/health"
	"google.golang.org/grpc/health/grpc_health_v1"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
	"peer/pb"
)

type talk struct {
	pb.UnimplementedTalkServer
}

func (talk) One(ctx context.Context, a *pb.Ask) (*pb.Say, error) {
	switch a.Name {
	case "fail":
		return nil, status.Error(codes.InvalidArgument, "näme is wrong: 100%\n")
	case "slow":
		select {
		case <-time.After(time.Duration(a.Count) * time.Millisecond):
		case <-ctx.Done():
			return nil, ctx.Err()
		}
	}
	md, _ := metadata.FromIncomingContext(ctx)
	if v := md.Get("x-ask"); len(v) > 0 {
		grpc.SetHeader(ctx, metadata.Pairs("x-head", v[0]))
		grpc.SetTrailer(ctx, metadata.Pairs("x-tail", v[0]))
	}
	return &pb.Say{Text: "hello " + a.Name, Number: int64(a.Count), Body: a.Body}, nil
}
func (talk) Many(a *pb.Ask, s pb.Talk_ManyServer) error {
	for i := int32(0); i < a.Count; i++ {
		if err := s.Send(&pb.Say{Text: a.Name, Number: int64(i), Body: a.Body}); err != nil {
			return err
		}
	}
	return nil
}
func (talk) Collect(s pb.Talk_CollectServer) error {
	out := &pb.Say{}
	for {
		a, err := s.Recv()
		if err == io.EOF {
			return s.SendAndClose(out)
		}
		if err != nil {
			return err
		}
		out.Text += a.Name
		out.Number += int64(a.Count) + int64(len(a.Body))
	}
}
func (talk) Both(s pb.Talk_BothServer) error {
	for {
		a, err := s.Recv()
		if err == io.EOF {
			return nil
		}
		if err != nil {
			return err
		}
		if err := s.Send(&pb.Say{Text: a.Name, Number: int64(a.Count), Body: a.Body}); err != nil {
			return err
		}
	}
}

func must(err error) {
	if err != nil {
		fmt.Println("FAIL", err)
		os.Exit(1)
	}
}

func serve() {
	l, err := net.Listen("tcp", "127.0.0.1:"+os.Args[2])
	must(err)
	opts := []grpc.ServerOption{grpc.MaxConcurrentStreams(100)}
	if len(os.Args) > 4 {
		c, err := credentials.NewServerTLSFromFile(os.Args[3], os.Args[4])
		must(err)
		opts = append(opts, grpc.Creds(c))
	}
	s := grpc.NewServer(opts...)
	pb.RegisterTalkServer(s, talk{})
	grpc_health_v1.RegisterHealthServer(s, health.NewServer())
	must(s.Serve(l))
}

var bad = false

func short(s string) string {
	if len(s) > 600 {
		return s[:600]
	}
	return s
}
func check(name string, ok bool, got ...any) {
	if ok {
		fmt.Println("ok  ", name)
	} else {
		bad = true
		fmt.Println("FAIL", name, short(fmt.Sprint(got...)))
	}
}

func call() {
	creds := insecure.NewCredentials()
	if len(os.Args) > 3 {
		c, err := credentials.NewClientTLSFromFile(os.Args[3], "localhost")
		must(err)
		creds = c
	}
	conn, err := grpc.NewClient(os.Args[2], grpc.WithTransportCredentials(creds), grpc.WithDefaultCallOptions(grpc.MaxCallRecvMsgSize(64<<20)))
	must(err)
	c := pb.NewTalkClient(conn)
	// Each check has its own time, so that one that hangs does not take that of all others.
	var ctx context.Context
	stop := func() {}
	next := func() {
		stop()
		ctx, stop = context.WithTimeout(context.Background(), 8*time.Second)
	}
	next()

	r, err := c.One(ctx, &pb.Ask{Name: "wörld", Count: -7})
	check("one answer", err == nil && r.Text == "hello wörld" && r.Number == -7, r, err)
	next()
	r, err = c.One(ctx, &pb.Ask{})
	check("an empty question", err == nil && r.Text == "hello " && r.Number == 0, r, err)
	next()
	_, err = c.One(ctx, &pb.Ask{Name: "fail"})
	check("a status with a text", status.Code(err) == codes.InvalidArgument && status.Convert(err).Message() == "näme is wrong: 100%\n", err)
	next()
	err = conn.Invoke(ctx, "/test.v1.Talk/Nothing", &pb.Ask{}, &pb.Say{})
	check("a method that is not there", status.Code(err) == codes.Unimplemented, err)
	next()

	var head, tail metadata.MD
	_, err = c.One(metadata.AppendToOutgoingContext(ctx, "x-ask", "a, b"), &pb.Ask{Name: "x"}, grpc.Header(&head), grpc.Trailer(&tail))
	check("metadata", err == nil && fmt.Sprint(head.Get("x-head")) == "[a, b]" && fmt.Sprint(tail.Get("x-tail")) == "[a, b]", head, tail, err)
	next()

	big := bytes.Repeat([]byte("0123456789abcdef"), 3<<16)
	r, err = c.One(ctx, &pb.Ask{Name: "big", Body: big})
	check("3 MB there and back", err == nil && bytes.Equal(r.GetBody(), big), len(r.GetBody()), err)
	next()
	_, err = c.One(ctx, &pb.Ask{Name: "too big", Body: bytes.Repeat(big, 2)})
	check("6 MB are too much", status.Code(err) == codes.ResourceExhausted, err)
	next()

	m, err := c.Many(ctx, &pb.Ask{Name: "m", Count: 3000, Body: big[:3000]})
	n := 0
	for err == nil {
		var s *pb.Say
		if s, err = m.Recv(); err == nil {
			if s.Number != int64(n) || len(s.Body) != 3000 {
				break
			}
			n++
		}
	}
	check("9 MB in 3000 answers", n == 3000 && err == io.EOF, n, err)
	next()
	m, err = c.Many(ctx, &pb.Ask{Name: "none"})
	if err == nil {
		_, err = m.Recv()
	}
	check("a stream with nothing in it", err == io.EOF, err)
	next()

	k, err := c.Collect(ctx)
	for i := 0; i < 2000 && err == nil; i++ {
		err = k.Send(&pb.Ask{Name: "a", Count: 1, Body: big[:3000]})
	}
	if err == nil {
		r, err = k.CloseAndRecv()
	}
	check("6 MB in 2000 questions", err == nil && len(r.Text) == 2000 && r.Number == 2000*3001, r, err)
	next()

	b, err := c.Both(ctx)
	n = 0
	for i := 0; i < 200 && err == nil; i++ {
		var s *pb.Say
		if err = b.Send(&pb.Ask{Name: "p", Count: int32(i)}); err == nil {
			if s, err = b.Recv(); err == nil && s.Number == int64(i) {
				n++
			}
		}
	}
	if err == nil {
		b.CloseSend()
		_, err = b.Recv()
	}
	check("to and fro 200 times", n == 200 && err == io.EOF, n, err)
	next()

	// Both directions full at once.
	b, err = c.Both(ctx)
	must(err)
	go func() {
		for i := 0; i < 300; i++ {
			b.Send(&pb.Ask{Count: int32(i), Body: big[:100000]})
		}
		b.CloseSend()
	}()
	n = 0
	for {
		var s *pb.Say
		if s, err = b.Recv(); err != nil || s.Number != int64(n) || len(s.Body) != 100000 {
			break
		}
		n++
	}
	check("30 MB to and fro at once", n == 300 && err == io.EOF, n, err)
	next()

	begin := time.Now()
	var w sync.WaitGroup
	var l sync.Mutex
	good := 0
	for i := 0; i < 500; i++ {
		w.Add(1)
		go func() {
			defer w.Done()
			r, err := c.One(ctx, &pb.Ask{Name: "slow", Count: int32(i % 100), Body: big[:i*10]})
			l.Lock()
			defer l.Unlock()
			if err == nil && r.Number == int64(i%100) && len(r.Body) == i*10 {
				good++
			} else if good >= 0 {
				fmt.Println("     ", i, err)
			}
		}()
	}
	w.Wait()
	check("500 at once", good == 500 && time.Since(begin) < 10*time.Second, good, time.Since(begin))
	next()

	soon, end := context.WithTimeout(ctx, 200*time.Millisecond)
	begin = time.Now()
	_, err = c.One(soon, &pb.Ask{Name: "slow", Count: 5000})
	end()
	check("no more time", status.Code(err) == codes.DeadlineExceeded && time.Since(begin) < time.Second, err)
	next()
	given, giveUp := context.WithCancel(ctx)
	m, err = c.Many(given, &pb.Ask{Count: 1000000, Body: big[:1000]})
	must(err)
	_, err = m.Recv()
	giveUp()
	for err == nil {
		_, err = m.Recv()
	}
	check("a stream that is given up", status.Code(err) == codes.Canceled, err)
	next()
	r, err = c.One(ctx, &pb.Ask{Name: "after"})
	check("and it goes on", err == nil && r.Text == "hello after", r, err)
	next()

	h, err := grpc_health_v1.NewHealthClient(conn).Check(ctx, &grpc_health_v1.HealthCheckRequest{})
	check("health", err == nil && h.Status == grpc_health_v1.HealthCheckResponse_SERVING, h, err)
	next()
	_, err = grpc_health_v1.NewHealthClient(conn).Check(ctx, &grpc_health_v1.HealthCheckRequest{Service: "nobody"})
	check("health of what is not there", status.Code(err) == codes.NotFound, err)
	next()
	if bad {
		os.Exit(1)
	}
}

func main() {
	if os.Args[1] == "serve" {
		serve()
	} else {
		call()
	}
}
