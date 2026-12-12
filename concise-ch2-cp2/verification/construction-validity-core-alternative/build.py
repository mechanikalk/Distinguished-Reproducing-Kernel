from pathlib import Path
import os,subprocess,json,time,sys
P=Path(__file__).resolve().parent
C=P.parent/'candidate'
lean='/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean'
env=dict(os.environ,LEAN_PATH=str(P),LEAN_SRC_PATH='',LEAN_NUM_THREADS='4')
mods=['CompactCubicCore','PolynomialSemanticsCore','CubicCheckerCore','ProductCertificateCore','IncidenceCertificateCore'] if '--dependencies' in sys.argv else []
if '--dependencies' not in sys.argv:mods=['ConstructionValidityCore']
rows=[]
for n in mods:
 source=(P if n!='ConstructionValidityCore' else C)/'Concise'/(n+'.lean')
 output=(P if n!='ConstructionValidityCore' else C)/'Concise'/(n+'.olean')
 command=[lean,'-DwarningAsError=true','-o',str(output),str(source)]
 start=time.time()
 with (P/(n+'.log')).open('w') as f:result=subprocess.run(command,cwd=source.parent.parent,env=env,stdout=f,stderr=subprocess.STDOUT)
 row={'module':n,'command':command,'returncode':result.returncode,'elapsed_seconds':time.time()-start};rows.append(row)
 (P/(n+'-result.json')).write_text(json.dumps(row,indent=2)+'\n')
 print(n,result.returncode,flush=True)
 if result.returncode:
  print((P/(n+'.log')).read_text());sys.exit(result.returncode)
