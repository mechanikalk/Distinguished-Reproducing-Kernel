"""Test whether changes to the input, transport and scalar tests are detected. Uses a disposable working directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,os,subprocess,zipfile,sys
src=Path("prior/ReturnRowInput.lean").read_text()
clause='(Q a e → twice H a e) ∧'
assert src.count(clause)==1
changed=src.replace(clause,'')
toolchain=subprocess.check_output([sys.argv[1] if len(sys.argv)>1 else 'lean','--print-prefix'],text=True).strip()
lean=str(Path(toolchain)/"bin"/"lean")
env={k:v for k,v in os.environ.items() if k not in ('LEAN_SYSROOT','LEAN_PATH','LEAN_SRC_PATH','LEAN_PLUGIN_PATH','PYTHONPATH')}
with TemporaryDirectory() as tmp:
 with zipfile.ZipFile('Transport.zip') as arc:
  assert arc.read("source/ReturnRowInput.lean").decode()==src
  code=arc.read("Check.lean").decode()
  assert code.count(clause)==1
  Path(tmp,"proofs").write_bytes(gzip.decompress(arc.read('proofs.gz')))
 for content,expected in [(src,None),(changed,None),(code.replace(clause,''),'Changed rows input')]:
  r=subprocess.run([lean,'-DwarningAsError=true','-s','131072','--stdin'],input=content,text=True,env=env,cwd=tmp,capture_output=True)
  if expected:
   assert r.returncode!=0 and expected in r.stdout, (r.returncode,r.stdout[:880],r.stderr[:220])
   print('Stored proof data rejected after deleting the period clause from the comparison statement.')
  else:
   assert r.returncode==0,r.stdout[:600]
   assert 'does not depend on any axioms' in r.stdout
   print('Well-typed standalone input' if content==src else 'Well-typed mutation')
 obs=Path('TransportInput.lean').read_text()
 calibration='matched Q v j u l → matched Q d k x l'
 altered='matched Q v j u l → matched Q v j u l'
 assert obs.count(calibration)==1 and code.count(calibration)==1
 for content,expected in [(obs,None),(obs.replace(calibration,altered),None),(code.replace(calibration,altered),'Changed input Concise.ContactInput.coherent')]:
  r=subprocess.run([lean,'-DwarningAsError=true','-s','131072','--stdin'],input=content,text=True,env=env,cwd=tmp,capture_output=True)
  if expected:
   assert r.returncode!=0 and expected in r.stdout,(r.returncode,r.stdout[:880],r.stderr[:220])
   print('Stored proof data rejected after weakening the comparison clause.')
  else:
   assert r.returncode==0 and 'does not depend on any axioms' in r.stdout,r.stdout[:800]
   print('Well-typed observation' if content==obs else 'Well-typed mutation')

with TemporaryDirectory() as tmp, zipfile.ZipFile('Recovery.zip') as arc:
    source=Path('TransportInput.lean').read_text()
    code=arc.read('Check.lean').decode()
    original='complexRow Q e x ∧ matched Q x e e x'
    altered='complexRow Q e x ∧ matched Q x e x e'
    assert source.count(original)==code.count(original)==1
    Path(tmp,'proofs').write_bytes(gzip.decompress(arc.read('proofs.gz')))
    for content,fail in [(source,False),(code,True)]:
        r=subprocess.run([lean,'-DwarningAsError=true','-s','131072','--stdin'],
                         input=content.replace(original,altered),text=True,env=env,cwd=tmp,capture_output=True)
        if fail:
            assert r.returncode!=0 and 'Changed input Concise.ContactInput.realRow' in r.stdout,r.stdout[:1100]
            print('Stored proof data rejected after replacing exchange with a repeated cell.')
        else:
            assert r.returncode==0 and "'Concise.ContactInput.realRow' does not depend on any axioms" in r.stdout
            print('Well-typed scalar mutation')
