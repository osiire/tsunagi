// The least that a server can do: epoll, read, write the same bytes. It looks at nothing. floor PORT
#define _GNU_SOURCE
#include <sys/epoll.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdlib.h>
#include <unistd.h>
int main(int c,char**v){ int one=1,s=socket(AF_INET,SOCK_STREAM,0),e=epoll_create1(0); struct sockaddr_in a={.sin_family=AF_INET,.sin_port=htons(18391),.sin_addr.s_addr=htonl(INADDR_LOOPBACK)};
 setsockopt(s,SOL_SOCKET,SO_REUSEADDR,&one,sizeof one); if(bind(s,(void*)&a,sizeof a)||listen(s,1024))return 1;
 struct epoll_event x={.events=EPOLLIN,.data.fd=s},l[256]; epoll_ctl(e,EPOLL_CTL_ADD,s,&x); static char b[65536];
 static const char r[]="HTTP/1.1 200 OK\r\nDate: Thu, 31 Dec 2026 10:57:57 GMT\r\nContent-Type: text/plain\r\nContent-Length: 13\r\n\r\nhello, world\n";
 for(;;){int n=epoll_wait(e,l,256,-1); for(int i=0;i<n;i++){int f=l[i].data.fd; if(f==s){int d=accept(s,0,0); setsockopt(d,IPPROTO_TCP,TCP_NODELAY,&one,sizeof one); x.data.fd=d; epoll_ctl(e,EPOLL_CTL_ADD,d,&x);}
  else if(read(f,b,sizeof b)<=0)close(f); else if(write(f,r,sizeof r-1)<0)close(f);}}}
