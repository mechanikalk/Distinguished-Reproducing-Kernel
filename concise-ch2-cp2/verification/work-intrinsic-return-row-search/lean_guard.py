"""Single-process budget for this copy. Decline work when monitoring is unavailable."""
import fcntl
import os
from pathlib import Path
import subprocess
import sys
import signal

LEAN_MB = 1024
RSS_MB = 1536
LOCK = Path('/tmp') / ('concise-proof-%d.lock' % os.getuid())
PROOF_JOBS = {'lean', 'lake', 'leanc', 'leanchecker', 'leanserver'}

class Stopped(Exception):
    pass

def exclusive(path):
    fd = os.open(path, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        os.close(fd)
        raise Stopped('Another guarded process is active. No job was queued.') from None
    return fd

def normal_pressure():
    if sys.platform == 'darwin':
        level = subprocess.check_output(['/usr/sbin/sysctl','-n',
            'kern.memorystatus_vm_pressure_level'], text=True, timeout=1).strip()
        if level != '1':
            raise Stopped('macOS memory pressure is elevated or unknown.')
    elif sys.platform.startswith('linux'):
        values = Path('/proc/meminfo').read_text().splitlines()
        available = next((int(v.split()[1]) for v in values if v.startswith('MemAvailable:')),0)
        if available < 4096 * 1024:
            raise Stopped('Insufficient available memory.')
    else:
        raise Stopped('No pressure monitor on this platform.')

def rss_kib(pid):
    """Use the same snapshot for RSS and overlap, including unguarded jobs."""
    snapshot = subprocess.check_output(
        ['/bin/ps', '-axww', '-o', 'pid=,rss=,comm='],
        text=True, errors='replace', timeout=1)
    own = None
    for line in snapshot.splitlines():
        if not line.strip():
            continue
        other, rss, exe = line.split(None, 2)
        if int(other) == pid:
            own = int(rss)
        elif Path(exe.strip()).name.lower() in PROOF_JOBS:
            raise Stopped('Another Lean or Lake job is active. No other job was touched.')
    if own is None:
        raise Stopped('Could not find the monitored process.')
    return own

def check(pid):
    normal_pressure()
    use = rss_kib(pid)
    if use <= 0 or use >= RSS_MB * 1024:
        raise Stopped('Resident memory is unavailable or above the guard threshold.')

def command(exe,args):
    if Path(exe).name != 'lean':
        raise Stopped('Only a Lean executable is supported.')
    if any(a.startswith(('-j','-M','--threads','--memory','-Dmax_memory','--server','--worker'))
           or a=='--' for a in args):
        raise Stopped('Guard settings cannot be replaced.')
    return [exe,'-j1','-M'+str(LEAN_MB),*args]

def supervise(cmd,fd):
    # Check access to both monitors before any compiler can start.
    check(os.getpid())
    child = subprocess.Popen(cmd,env=dict(os.environ,LEAN_NUM_THREADS='1'),pass_fds=(fd,))
    try:
        while True:
            try:
                return child.wait(timeout=0.25)
            except subprocess.TimeoutExpired:
                try:
                    check(child.pid)
                except (OSError, ValueError, subprocess.SubprocessError, Stopped):
                    if child.poll() is not None:
                        return child.returncode
                    raise
    finally:
        if child.poll() is None:
            child.kill()
            child.wait()

def main(exe,args):
    cmd = command(exe,args)
    fd = exclusive(LOCK)
    try:
        return supervise(cmd,fd)
    finally:
        os.close(fd)

def interrupt(signum, frame):
    raise Stopped('Interrupted. The guarded job will stop.')

if __name__=='__main__':
    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig,interrupt)
    try:
        sys.exit(main(sys.argv[1],sys.argv[2:]))
    except (Stopped,OSError,subprocess.SubprocessError,ValueError) as err:
        print('Lean guard stopped the job.',err,file=sys.stderr)
        sys.exit(75)
