cd ~/.cache/tsunagi-ownership/spike; W=$HOME/projs/tsunagi-ownership
for x in "StoreOld $W/programs/Store/Main.lean" "StoreNew $HOME/projs/tsunagi/programs/Store/Main.lean" "Measured $W/programs/Measured/Main.lean"; do set -- $x; echo "== $1"; bash judge.sh $1 $2; done
