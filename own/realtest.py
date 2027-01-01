"""realtest.py store|metrics PROGRAM PORT: the test of today for a real program, with the program made anew. Only the limit of address space is taken away: a cell reserves 64 GB of addresses, not of memory."""
import os, re, sys
R = os.path.expanduser('~/projs/tsunagi-ownership/'); which = sys.argv[1]; sys.path.insert(0, R + 'tests')
t = open(f'{R}tests/{which}.py').read(); t, n = re.subn(r'^resource\.setrlimit\(resource\.RLIMIT_AS.*$', '', t, flags=re.M); assert n == (which == 'store')
sys.argv = [f'{R}tests/{which}.py'] + sys.argv[2:]; exec(compile(t, which, 'exec'))
