"""Test whether deleting the four-step clause is detected. Uses a disposable working directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,os,subprocess,zipfile,sys
src=Path("ReturnBareInput.lean").read_text()
clause='(M a o → ∃ j, H a j ∧ H j e) ∧'
assert src.count(clause)==1
changed=src.replace(clause,'')
toolchain=subprocess.check_output([sys.argv[1] if len(sys.argv)>1 else 'lean','--print-prefix'],text=True).strip()
lean=str(Path(toolchain)/"bin"/"lean")
env={k:v for k,v in os.environ.items() if k not in ('LEAN_SYSROOT','LEAN_PATH','LEAN_SRC_PATH','LEAN_PLUGIN_PATH','PYTHONPATH')}
with TemporaryDirectory() as tmp:
 with zipfile.ZipFile('Squares.zip') as arc:
  assert arc.read("source/ReturnBareInput.lean").decode()==src
  code=arc.read("Check.lean").decode()
  assert code.count(clause)==1
  Path(tmp,"proofs").write_bytes(gzip.decompress(arc.read('proofs.gz')))
 for content,expected in [(src,None),(changed,None),(code.replace(clause,''),'Changed local input')]:
  r=subprocess.run([lean,'-DwarningAsError=true','-s','131072','--stdin'],input=content,text=True,env=env,cwd=tmp,capture_output=True)
  if expected:
   assert r.returncode!=0 and expected in r.stdout, (r.returncode,r.stdout[:880],r.stderr[:220])
   print('Stored proof data rejected after deleting the period clause from the comparison statement.')
  else:
   assert r.returncode==0,r.stdout[:600]
   assert 'does not depend on any axioms' in r.stdout
   print('Well-typed standalone input' if content==src else 'Well-typed mutation')
