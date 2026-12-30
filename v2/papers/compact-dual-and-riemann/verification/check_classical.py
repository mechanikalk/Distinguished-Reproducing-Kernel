"""Replay the classical comparison using the existing paper's pinned dependencies."""
from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
V2 = HERE.parents[2]
FPL = V2.parent
sys.path.insert(0, str(V2 / 'research/hilbert-polya/extensions'))
import check_arithmetic_root_closure as classical
sys.path.insert(0, str(FPL / 'concise-ch2-cp2-rh/.build/base'))
import check as base

PROOFS = [HERE / (name + '.lean') for name in
          ('AdjointReturn', 'ZetaAdjointLaw', 'ZeroAdjoint', 'ArithmeticSections')]
DEPS = [*classical.SOURCES, *(classical.EXTENSIONS / (name + '.lean') for name in
        ('JointOrbitBoundedness', 'ChartOrbitGeometry', 'ReflectedRootBounds',
         'ReciprocalPacketGeometry')),
        classical.SPECTRAL / 'ScaleOrbitClosure.lean',
        classical.SPECTRAL / 'FractionalPartMellin.lean']


@contextmanager
def worker():
    if base.digest(base.LEAN) != base.COMPILER or base.BUDGET != 9536:
        raise RuntimeError('Check compiler and memory budget')
    base.guard.RSS_MB = base.guard.LEAN_MB = base.BUDGET
    while True:
        try:
            fd = base.guard.exclusive(base.guard.LOCK)
            break
        except base.guard.Stopped as exc:
            if 'Another guarded process' not in str(exc):
                raise
            # Wait for a release without polling. The guard itself must
            # still grant its exclusive lock above before any Lean run.
            ready = os.open(base.guard.LOCK, os.O_RDWR | os.O_NOFOLLOW)
            try:
                fcntl.flock(ready, fcntl.LOCK_EX)
            finally:
                os.close(ready)
    try:
        yield fd
    finally:
        os.close(fd)


def check_once(source, stage, fd):
    print('Checking', source.name, flush=True)
    out = stage / (source.stem + '.olean')
    args = ['-DwarningAsError=true', '-DElab.async=false', '-R', str(source.parent),
            '-o', str(out), str(source)]
    cmd = base.guard.command(str(base.LEAN), args)
    with tempfile.TemporaryFile() as log:
        saved = os.dup(1)
        try:
            os.dup2(log.fileno(), 1)
            code = base.guard.supervise(cmd, fd)
        finally:
            os.dup2(saved, 1)
            os.close(saved)
        log.seek(0)
        report = log.read().decode()
    if code or source in PROOFS:
        print(report, end='', flush=True)
    if code:
        raise SystemExit(code)
    if source in PROOFS:
        classical.check_roots(source, report)


def check(source, stage, fd):
    # As in the other guarded replays, discard interrupted output and retry
    # a failed RSS sample under the same lock and limits. Never retry Lean errors.
    for attempt in range(3):
        try:
            return check_once(source, stage, fd)
        except subprocess.TimeoutExpired as err:
            # The guard terminates the child on a missed process snapshot.
            # Start that module again under full supervision.
            if not err.cmd or err.cmd[0] != '/bin/ps' or attempt == 2:
                raise
            print('Guard process snapshot timed out, retrying', source.name, flush=True)
        except base.guard.Stopped as err:
            if str(err) != 'Resident memory is unavailable or above the guard threshold.' or attempt == 2:
                raise
            print('Guard lost the memory sample or reached its limit, retrying', source.name, flush=True)


def replay(stage):
    paths = [stage, FPL / '.lake/build/lib/lean',
             *sorted((FPL / '.lake/packages').glob('*/.lake/build/lib/lean'))]
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str, paths))
    with worker() as fd:
        for p in [*DEPS, *PROOFS]:
            check(p, stage, fd)
    print('Classical comparison passed the existing axiom audit.')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='adjoint-return-') as build:
        replay(Path(build))
