module
public import TsunagiRabbitmqPostgres.Handle
public import TsunagiRabbitmqPostgres.Send
public import TsunagiPostgres.Tls
public import TsunagiRabbitmq.Tls
/-! `rmqPostgres` once more, with both servers over TLS. If only one of them is on another computer, a program makes its own copy with a line like these. -/

@[expose] public section
namespace Tsunagi

tsu use rmqPostgresWork as rmqPostgresWorkTls with postgres as postgresTls
tsu use rmqPostgres as rmqPostgresTls with rmqPostgresWork as rmqPostgresWorkTls, postgres as postgresTls, rmq as rmqTls

end Tsunagi
