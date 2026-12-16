from pathlib import Path
import sys
GUARD = [sys.executable, "-B", str(Path(__file__).resolve().parent.parent / "lean_guard.py")]
import subprocess,os
p=Path.cwd()
base=p.parents[2]
z=p.parents[1]/'work-intrinsic-observed-return/search/search-input.txt'
src='import TrackModels\n'+z.read_text().split('/-! Construct a new')[0]+(p/'Demo.lean').read_text()
libs=[p.parent,(p.parent/'lean_path.txt').read_text().strip()]
libs.extend(d/'.lake/build/lib/lean' for d in sorted((base/'.lake/packages').iterdir()) if (d/'.lake/build/lib/lean').is_dir())
prefix=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
env=dict(os.environ,LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',LEAN_SYSROOT=str(prefix))
r=subprocess.run(GUARD+[str(prefix/'bin/lean'),'-s','131072','-DwarningAsError=true','--stdin'],input=src,env=env,text=True,capture_output=True)
Path("Trial.log").write_text(r.stdout+r.stderr)
print((r.stdout+r.stderr)[-1250:])
raise SystemExit(r.returncode)
