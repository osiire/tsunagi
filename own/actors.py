"""actors.py write | actors.py PROGRAM PORT: `tests/actors.py` of today, with the program made anew. `write` takes its source from there."""
import os, re, sys
R = os.path.expanduser('~/projs/tsunagi-ownership/'); t = open(R + 'tests/actors.py').read()
if sys.argv[1] == 'write':
    p = re.search(r"PROGRAM = '''(.*?)\n'''\n", t, re.S).group(1).replace('\\\\', '\\').replace('PORT', '18391')
    open('ActProg.lean', 'w').write('module\npublic import Tsunagi public import TsunagiHttp\npublic section\nopen Tsunagi\n' + p + '\n'); sys.exit()
me, port = os.path.abspath(sys.argv[1]), sys.argv[2]; sys.path.insert(0, R + 'tests'); import build, shutil
def made(d, name, text, head=''):
    if name != 'queue': return False, 'only the large one'
    shutil.copy(me, f'{d}/{name}'); return True, ''
# One after the other, so that the server is there first.
assert t.count('[connect() for _ in range(12)]') == 1; t = t.replace('[connect() for _ in range(12)]', '[(time.sleep(.01), connect())[1] for _ in range(12)]')
build.build = made; sys.argv = ['actors.py', port]; exec(compile(t, 'actors.py', 'exec'))
