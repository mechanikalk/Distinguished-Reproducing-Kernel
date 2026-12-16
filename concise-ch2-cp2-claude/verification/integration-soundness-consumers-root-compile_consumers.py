from pathlib import Path
import hashlib,json,os,subprocess,time
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
D=Path('/private/tmp/CH2SoundnessConsumers')
env=os.environ.copy();env['LEAN_PATH']=(D/'LEAN_PATH').read_text().strip()
rows=[]
for n in ['ConstructiveCertifiedSoundness','SolutionMembership','CubicCertificate',
          'CubicSolution','ProductSolution','IncidenceSolution','SignedIncidenceSolution',
          'FieldIncidenceSolution','ProjectionSolution','PowerCertificateSemantics',
          'ProjectorCertificateSemantics','CompatibleCertificate']:
    p=D/'Concise'/(n+'.lean');out=D/'Concise'/(n+'.olean')
    assert not out.is_symlink()
    cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean',
         '-DwarningAsError=true','-R',str(D),'-o',str(out),str(p)]
    t=time.monotonic();q=subprocess.run(cmd,cwd=R,env=env,text=True,capture_output=True)
    (D/(n+'.log')).write_text(q.stdout+q.stderr)
    row={'module':'Concise.'+n,'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
         'exit_code':q.returncode,'seconds':time.monotonic()-t,'command':cmd}
    rows.append(row);(D/'compile-results.json').write_text(json.dumps(rows,indent=2)+'\n')
    print(json.dumps(row),flush=True)
    if q.returncode:
        print(q.stdout+q.stderr,flush=True)
        raise SystemExit(q.returncode)
