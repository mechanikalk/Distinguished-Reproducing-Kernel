from pathlib import Path
import os,subprocess,sys,time,json
D=Path('/private/tmp/CH2HamiltonianIntegration')
name=sys.argv[1]
src=D/(name+'.lean')
args=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-j1','-DwarningAsError=true','-R',str(D)]
if name=='Concise/HamiltonianNormalization':args+=['-o',str(D/(name+'.olean'))]
args+=[str(src)]
log=D/(name.replace('/','-')+'.log');start=time.monotonic()
with log.open('w') as out:r=subprocess.run(args,env=dict(os.environ,LEAN_PATH=(D/'LEAN_PATH').read_text()),stdout=out,stderr=subprocess.STDOUT)
result={'command':args,'returncode':r.returncode,'elapsed_seconds':time.monotonic()-start}
(D/(name.replace('/','-')+'-result.json')).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result));print(log.read_text()[-10000:]);sys.exit(r.returncode)
