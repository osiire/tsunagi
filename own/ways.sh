# ways.sh NAME MODULE: which arrays of cells would be copied, and by way of which functions. The C is made all the same, in sv/NAME.c
cd ~/.cache/tsunagi-ownership/spike; export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH
rm -f sv/$1.c; printf 'import Steps\nimport %s\n#eval Own.steps "sv/%s.c" ""\n' $2 $1 > sv/Go_$1.lean; WAYS=1 lake env lean sv/Go_$1.lean > sv/$1.txt 2>&1; grep "^way\|error" sv/$1.txt | sed 's/Lean.Name.mkNum `_uniq //g; s/Give.Why.//' | cut -c1-500 | sort -u | head -${3:-30}
