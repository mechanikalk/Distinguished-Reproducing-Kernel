"""Use the same process lock, compiler and memory ceiling as the source project."""
import hashlib
import os
from pathlib import Path
import time

from lean_guard import LOCK, Stopped, command, exclusive, supervise
import lean_guard

ROOT = Path(__file__).resolve().parents[1]
LEAN = Path(os.environ.get('MODULAR_LEAN', Path.home() /
    '.elan/manual-toolchains/lean-4.29.1-direct/bin/lean'))
COMPILER = 'b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997'
FLAGS = ['-DElab.async=false', '-DwarningAsError=true', '-DmaxErrors=60',
         '-DmaxHeartbeats=10000000', '-DmaxRecDepth=8192']
lean_guard.LEAN_MB = lean_guard.RSS_MB = 9536


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compile_modules(modules):
    require(sha(LEAN.read_bytes()) == COMPILER, 'Use the pinned Lean 4.29.1 compiler')
    start = time.monotonic()
    while True:
        try:
            fd = exclusive(LOCK)
            break
        except Stopped as err:
            if 'Another guarded process' not in str(err):
                raise
            time.sleep(0.5)
    try:
        print(f'Acquired the shared guard after {time.monotonic() - start:.1f}s.', flush=True)
        for module in modules:
            print(f'Checking {module}', flush=True)
            args = [*FLAGS, '-R', '.', '-o', module + '.olean', module + '.lean']
            require(supervise(command(str(LEAN), args), fd) == 0, 'Failed ' + module)
    finally:
        os.close(fd)
