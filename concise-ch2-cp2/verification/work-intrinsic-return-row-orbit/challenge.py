"""Change well-typed operation arguments in memory and require a dependent proof to fail."""
import gzip,os,subprocess,sys,tempfile,zipfile
from pathlib import Path
from replay import ROOT, NS, require
def main(lean):
    env={k:v for k,v in os.environ.items() if k not in
         ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','LEAN_PACKAGE_NAME')}
    prefix=subprocess.check_output([lean,'--print-prefix'],text=True,env=env,cwd=ROOT).strip()
    exe=str(Path(prefix)/'bin'/'lean')
    for arc,tests in [
        ('Motion',[('trq_move','am_mul',7)]),
        ('Limits',[('trq_approach','ro_less',6)]),
        ('History',[('trq_close','ro_less',6),('trq_persist','ro_less',6)])]:
        with tempfile.TemporaryDirectory() as tmp, zipfile.ZipFile(ROOT/(arc+'.zip')) as z:
            Path(tmp,'proofs').write_bytes(gzip.decompress(z.read('proofs.gz')))
            src=z.read('Check.lean').decode()
            src=src[:src.index('  let checked ← checkKernel input start')]
            for target,op,count in tests:
                snippet=src+'''  let target := `TARGET
  let op := `OPNAME
  let some (.defnInfo h) := input[target]? | throwError "missing definition"
  let changed := h.value.replace fun z =>
    if z.isAppOfArity op ARITY then
      let args := z.getAppArgs
      some (mkAppN z.getAppFn ((args.set! LEFT args[RIGHT]!).set! RIGHT args[LEFT]!))
    else none
  if changed == h.value then throwError "mutation had no effect"
  let perturbed := input.insert target (.defnInfo { h with value := changed })
  let _ ← checkKernel perturbed start
  throwError "unexpected successful replay"
  pure ()
'''.replace('TARGET',NS+target).replace('OPNAME',NS+op).replace('ARITY',str(count)).replace('LEFT',str(count-2)).replace('RIGHT',str(count-1))
                r=subprocess.run([exe,'-DwarningAsError=true','-s','131072','--stdin'],input=snippet,
                  text=True,capture_output=True,env=env,cwd=tmp)
                key='Kernel rejected '+NS
                require(r.returncode and key in r.stdout,(r.stdout+r.stderr)[:1550])
                name=r.stdout.split(key,1)[1].split(':',1)[0]
                require(name!=target and name.startswith(('trq_','tre_','trm_','trs_')),name)
                print(target,'changed. Kernel rejected',name,flush=True)

if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else 'lean')
