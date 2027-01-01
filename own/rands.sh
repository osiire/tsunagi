# rands.sh FROM TO: several seeds, three at a time
cd ~/.cache/tsunagi-ownership/spike; seq $1 $2 | xargs -P 3 -I{} bash rand.sh {} ${3:-60}
