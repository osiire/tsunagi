FROM golang:1.26
RUN apt-get update -qq && apt-get install -y -qq protobuf-compiler >/dev/null
RUN go install google.golang.org/protobuf/cmd/protoc-gen-go@latest && go install google.golang.org/grpc/cmd/protoc-gen-go-grpc@latest
WORKDIR /w
COPY talk.proto peer.go ./
RUN go mod init peer && protoc --go_out=. --go_opt=module=peer --go-grpc_out=. --go-grpc_opt=module=peer talk.proto && go mod tidy && go build -o /peer .
ENTRYPOINT ["/peer"]
