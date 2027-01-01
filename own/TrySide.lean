import OwnTry
def main : IO Unit := for i in [0:60] do IO.print (Try.all i)
