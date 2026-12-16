"""Run read-only candidate checks, redirecting their sole output to this review directory."""
from pathlib import Path
import contextlib, hashlib, io, json, sys
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
Q=R/'verification/work-construction-validity'; C=Q/'checker'; D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(C/'check_concise.py')=='f1eb1d6f3d3ea0a9ccd8332767c18bd5408a9d9c3b3dd2ffe68c74b89b6ca0ff'
assert sha(C/'checker-inputs-candidate.json')=='ed552ac51ee12233b33001f44697e8a80270b9c5481848ff1c000bb36e3b41f7'
final='--final' in sys.argv
outdir=D/('final-execution' if final else 'provisional-execution');outdir.mkdir(exist_ok=True)
sys.dont_write_bytecode=True
original_write=Path.write_text
pins={str(p):sha(p) for p in [C/'check_concise.py', C/'checker-inputs-candidate.json',C/'verify_checker_delta.py',C/'preflight_checker.py',Q/'concise-audit/local-references-raw.json',Q/'concise-audit/owned-axioms.json',R/'scripts/check_concise.py',R/'verification/concise-audit.json']}
for helper,output in [('verify_checker_delta.py','bounded-delta.json'),('preflight_checker.py','candidate-preflight.json')]:
 target=outdir/output; assert not target.exists(),target
 def redirected(path,data,*a,**kw):
  assert path==C/output,('unexpected write',path)
  return original_write(target,data,*a,**kw)
 Path.write_text=redirected
 sys.argv=[str(C/helper)]+(['--final'] if final and helper=='preflight_checker.py' else [])
 log=io.StringIO()
 try:
  with contextlib.redirect_stdout(log):exec(compile((C/helper).read_text(),str(C/helper),'exec'),{'__name__':'__main__','__file__':str(C/helper)})
 finally:Path.write_text=original_write
 (outdir/(helper+'.log')).write_text(log.getvalue())
for p,h in pins.items():assert sha(Path(p))==h,p
(outdir/'execution.json').write_text(json.dumps({'status':'passed','final_mode':final,'unchanged_inputs':pins,'only_outputs_written_under':str(outdir),'no_main_writes':True},indent=2)+'\n')
print(json.dumps({'status':'passed','final_mode':final,'output':str(outdir)},indent=2))
