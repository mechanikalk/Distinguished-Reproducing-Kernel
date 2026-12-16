"""Inspect the real elaborator imports separately from kernel replay."""
from pathlib import Path
import hashlib, json, re, subprocess, sys

root = Path(__file__).resolve().parent
prior = root.parent / 'work-intrinsic-script-limits'
runner = (root / 'run_joint.py').read_text()
header = 'import TurnAdjoint\nimport GrowthModel\nimport Lean\n'
if 'parts=[' + repr(header) + ']' not in runner:
    raise RuntimeError('Replay header changed')
# Each local module is elaborated in the concatenation after stripping
# these local import headers. Check their individual imports as well.
sources = sorted(root.glob('*.lean')) + sorted((root/'fold').glob('*.lean'))
if len(sources)!=406: raise ValueError('Expected 404 main and 2 supplemental sources')
names = {f.stem for f in sources}
external = set()
for src in sources:
    entries = re.findall(r'^import ([^\n]+)', src.read_text(), re.M)
    external.update(m for s in entries for m in s.split() if m not in names)
if not external.issubset({'Lean','TurnAdjoint','GrowthModel'}):
    raise RuntimeError('Unexpected source imports ' + repr(sorted(external)))
src = header + """open Lean
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if m.toString.startsWith "Mathlib" then throwError "Unexpected Mathlib import {m}"
    IO.println ("MODULE " ++ m.toString)
  IO.println s!"COUNT {env.header.moduleNames.size}"
"""
out = subprocess.run(['sh','lean.sh','--stdin'],input=src,text=True,
    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=prior)
if out.returncode:
    print(out.stdout[-3000:])
    raise SystemExit(1)
modules = [s[7:] for s in out.stdout.splitlines() if s.startswith('MODULE ')]
if not modules or len(set(modules)) != len(modules) or f'COUNT {len(modules)}' not in out.stdout.splitlines():
    raise RuntimeError("Import count mismatch")
if not {'Lean','TurnAdjoint','GrowthModel'}.issubset(modules):
    raise RuntimeError("Missing elaborator dependency")
data = dict(root_imports=header.splitlines(), local_files=len(sources),
            external_source_imports=sorted(external), module_count=len(modules),
            mathlib=[m for m in modules if m.startswith('Mathlib')],
            runner_sha256=hashlib.sha256(runner.encode()).hexdigest(),
            supplement_sha256=hashlib.sha256((root/'fold/replay.py').read_bytes()).hexdigest(),
            modules=sorted(modules))
path=root/'joint-imports.json'
if '--save' in sys.argv:
    path.write_text(json.dumps(data,indent=2)+'\n')
elif data != json.loads(path.read_text()):
    raise RuntimeError('Elaborator module inventory changed')
print('Compared',len(sources),'source import headers and',len(modules),'loaded modules. No Mathlib imports.')
