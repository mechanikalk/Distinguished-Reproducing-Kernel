"""Read-only replay of strict build and bounded inventory evidence for the legacy full complex comparison review."""
from pathlib import Path
from collections import Counter
import hashlib,json
P=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()

def verify(selected, summary_name=None):
    pins={}
    def bind(p,h=None):
        p=Path(p).resolve(); actual=sha(p)
        assert h is None or actual==h,(str(p),h,actual)
        pins[str(p)]=actual
    for name,attempt in selected.items():
        b=P/'builds'/name/attempt
        r=json.loads((b/'result.json').read_text());i=json.loads((b/'inputs.json').read_text())
        assert r['status']=='passed' and r['exit_code']==0 and r['inputs_unchanged']
        assert r['command']==i['command'] and '-DwarningAsError=true' in r['command']
        assert '-o' in r['command'] and '-i' not in r['command'] and '-c' not in r['command']
        bind(P/f'{name}.lean',r['source_sha256']);bind(i['source_snapshot'],r['source_sha256'])
        bind(P/f'{name}.olean',r['artifact_sha256']);bind(r['artifact'],r['artifact_sha256'])
        bind(b/'inputs.json',r['inputs_sha256']);bind(b/'output.log',r['output_log_sha256'])
        bind(i['command'][0],i['compiler_sha256']);bind(b/'result.json')
        for f,h in r['dependencies'].items():
            path=Path(f)
            bind(path if path.is_absolute() else Path(i['cwd'])/path,h)
    inventory=None
    if summary_name:
        s=json.loads((P/summary_name).read_text())
        for f,h in s['reviewed_files'].items():bind(f,h)
        bind(P/summary_name)
        a=json.loads((P/'owned-axioms.json').read_text());bind(P/'owned-axioms.json')
        assert a['status']=='passed' and a['owned_count']==len(a['rows'])
        assert a['theorem_count']==sum(x['is_theorem'] for x in a['rows'])
        assert len({x['name'] for x in a['rows']})==len(a['rows'])
        if 'owned_modules' in a:
            assert set(a['owned_modules'])=={x['module'] for x in a['rows']}
        assert any(n.startswith('Mathlib') for n in a['actual_imports'])
        assert any(n.startswith('Drk') for n in a['actual_imports'])
        counts=Counter(','.join(sorted(x['axioms'])) or '[]' for x in a['rows'])
        assert dict(counts)==s['axiom_distribution']
        assert s['owned_count']==a['owned_count'] and s['theorem_count']==a['theorem_count']
        assert all(set(x['axioms']) <= {'Classical.choice','propext','Quot.sound'} for x in a['rows'])
        inventory={'owned_count':a['owned_count'],'theorem_count':a['theorem_count'],'axiom_distribution':dict(counts)}
    bind(Path(__file__))
    return pins,inventory

if __name__=='__main__':
    pins,inventory=verify({'NativeCauchyComplexLimits':'0002','NativeCauchyComplexEquivalence':'0002','NativeCompletedComplexGeometry':'0001','ComplexComparisonAxioms':'0001'},'summary.json')
    print(json.dumps({'status':'passed','pins':len(pins),'inventory':inventory}))
