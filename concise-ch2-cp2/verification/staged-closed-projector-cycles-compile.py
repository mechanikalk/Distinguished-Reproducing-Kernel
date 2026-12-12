from pathlib import Path
import os,subprocess
r=Path.cwd();t=Path('/private/tmp/CH2ClosedProjectorCycles')
for src in [r/'.lake/build/lib/lean/Concise',Path('/private/tmp/CH2TraceProjectors/Concise')]:
 for f in src.iterdir():
  q=t/'Concise'/f.name
  if not q.exists(): q.symlink_to(f)
env=dict(os.environ, LEAN_PATH=':'.join(map(str,[t,r/'.lake/build/lib/lean',*sorted((r/'.lake/packages').glob('*/.lake/build/lib/lean'))])))
with (t/'compile.log').open('w') as out:
 p=subprocess.run(['lean','-j4','-DwarningAsError=true','-R',str(t),'-o',str(t/'Concise/ClosedProjectorCyclesDraft.olean'),str(t/'Concise/ClosedProjectorCyclesDraft.lean')],env=env,stdout=out,stderr=subprocess.STDOUT)
print(p.returncode); print((t/'compile.log').read_text()[-12000:])
