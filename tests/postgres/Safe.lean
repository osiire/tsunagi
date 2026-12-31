/-! `postgresTlsSettings`, of a file with settings if there is one, and else of the environment. Asks one question over the pool. -/
structure Config where
  database : postgresTlsSettings.Config
tsu config settings of Config file ".safe.conf" environment "SAFE" check fun c => c.database.wrong
tsu function databaseIn (config : Config) -> ok (config : postgresTlsSettings.Config) := ok config.database
tsu function asked -> ok (sql : postgres.Sql) := ok sql!"select ssl from pg_stat_ssl where pid = pg_backend_pid()"
tsu function rowText (rows : postgres.Rows) -> ok (text : text) := ok s!"{(rows.rows.toList.filterMap fun r => (r.get 0 : Option Bool))}"
tsu part failure (why : text) -> never
  write text=why
    | ok | err => exit status=1
tsu main (outside : outside)
  environment name="FROM" text=from_
    | missing =>
      postgresTlsSettings.setUp most=2 answer=100000
        | failed => failure
    | ok =>
      settings.load
        | bad => failure
      databaseIn
      postgresTlsSettings.take
        | failed => failure
  asked
  postgresTls.poolQuery seconds=5
    | refused => write text="refused"
        | ok | err => exit status=1
    | none | lost => failure
  rowText
  write
    | ok | err => exit status=0
