"""Apply reviewed additions only after every source/evidence guard succeeds."""
from pathlib import Path
import hashlib
import json

R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
B=Path('/private/tmp/CH2BisectorFrameBaseline')
Q=Path(__file__).parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())

def main():
    pins=read(Q/'application-inputs.json')
    assert pins['ready'] is True
    baseline=read(B/'manifest.json')
    oldreport=read(B/'verification/concise-audit.json')
    current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
    assert len(current)==102 and current==oldreport['source_sha256']
    for path,digest in pins['files'].items():
        p=Path(path); assert p.is_file() and not p.is_symlink() and sha(p)==digest,path
    assert sha(R/'verification/concise-audit.json')==baseline['main_report_sha256']
    assert sha(R/'scripts/check_concise.py')==baseline['files']['scripts/check_concise.py']
    assert sha(R/'verification/staged-drafts.json')==baseline['files']['verification/staged-drafts.json']
    review=read(Path(pins['checker_review']))
    assert review['status']=='passed' and review['reviewed_checker_sha256']==sha(Q/'check_concise.py')
    sources=pins['sources']; drafts=pins['drafts']
    assert len(sources)==4 and len(drafts)==4
    assert {x['target'] for x in sources}=={
        'Concise/BisectorDescent.lean','Concise/FrameCompletionExtension.lean',
        'Concise/ConstructiveScope.lean','Concise/ConstructiveScopeBridge.lean'}
    changes={}
    for x in sources:
        assert x['target'] not in current and not (R/x['target']).exists()
        assert sha(Path(x['source']))==x['sha256']
        changes[R/x['target']]=Path(x['source']).read_bytes()
    stages=read(R/'verification/staged-drafts.json')
    assert len(stages)==80 and all('integrated_successor' in e for e in stages)
    for x in drafts:
        assert not (R/x['target']).exists()
        assert sha(Path(x['source']))==x['sha256']
        assert (R/x['verification_manifest']).is_file()
        changes[R/x['target']]=Path(x['source']).read_bytes()
        stages.append({'path':x['target'],'sha256':x['sha256'],'source_copy':x['source'],
            'status':'checked-staging-only-main-integration-pending','scope':x['scope'],
            'verification_manifest':x['verification_manifest'],'intended_successor':x['intended_successor']})
    entry=(R/'Concise.lean').read_text(); marker='\n/-! Concise checked interface'
    assert entry.count(marker)==1
    imports=''.join('\nimport '+x['target'][:-5].replace('/','.') for x in sources)
    changes[R/'Concise.lean']=entry.replace(marker,imports+'\n'+marker).encode()
    changes[R/'scripts/check_concise.py']=(Q/'check_concise.py').read_bytes()
    changes[R/'verification/staged-drafts.json']=(json.dumps(stages,indent=2)+'\n').encode()
    for x in pins['top_manifests']:
        assert not (R/x['target']).exists()
        assert sha(Path(x['source']))==x['sha256']
        changes[R/x['target']]=Path(x['source']).read_bytes()
    assert len(pins['top_manifests'])==3
    for p,data in changes.items():
        assert p.resolve().is_relative_to(R.resolve())
    for p,data in changes.items():
        p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(data)
    updated={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
    assert len(updated)==106 and len(stages)==84
    assert {n for n,h in current.items() if updated[n]!=h}=={'Concise.lean'}
    result={'status':'applied-awaiting-fresh-main-audit','source_sha256':updated,
        'checker_sha256':sha(R/'scripts/check_concise.py'),'stages':84,'previous_stages':80,
        'old_main_report_sha256':sha(R/'verification/concise-audit.json'),
        'unchanged_old_modules':101,'new_modules':4,'new_top_manifests':3,'goal_status':'active'}
    (Q/'application-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Applied four additions:106sourcefiles/84stages; old101proofmodules unchanged. Fresh audit required.')

if __name__=='__main__':
    main()
