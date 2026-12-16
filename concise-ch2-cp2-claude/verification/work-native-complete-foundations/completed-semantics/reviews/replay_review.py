"""Read-only verification of the selected semantic builds and bounded owned inventory."""
from pathlib import Path
from collections import Counter
import json,hashlib
P=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def verify(selected):
    pins={}
    def bind(p,digest=None):
        p=Path(p).resolve();h=sha(p)
        assert digest is None or h==digest,(str(p),digest,h)
        pins[str(p)]=h
    for module,attempt in selected.items():
        b=P/'builds'/attempt
        r=json.loads((b/'result.json').read_text());i=json.loads((b/'inputs.json').read_text())
        assert r['status']=='passed' and r['exit_code']==0 and r['all_inputs_unchanged']
        assert '-DwarningAsError=true' in i['command'] and '-o' in i['command']
        assert '-i' not in i['command'] and '-c' not in i['command']
        assert Path(i['command'][-1]).resolve()==P/(module+'.lean')
        assert Path(i['command'][i['command'].index('-o')+1]).resolve()==b/(module+'.olean')
        bind(P/(module+'.lean'),r['source_sha256']);bind(i['source_snapshot'],r['source_sha256'])
        bind(b/(module+'.olean'),r['artifact_sha256']);bind(P/(module+'.olean'),r['artifact_sha256'])
        bind(b/'inputs.json',r['inputs_sha256']);bind(b/'output.log',r['output_log_sha256'])
        bind(b/'result.json');bind(b/'deps.stdout');bind(b/'deps.stderr')
        for f,h in i['files'].items():bind(f,h)
    a=json.loads((P/'owned-axioms.json').read_text());bind(P/'owned-axioms.json')
    assert a['status']=='passed'
    assert a['owned_count']==len(a['rows'])==len({r['name'] for r in a['rows']})
    assert a['theorem_count']==sum(r['is_theorem'] for r in a['rows'])
    assert set(r['module'] for r in a['rows'])==set(selected)-{'CompletedSemanticsAxioms'}
    assert not any(n.startswith(('Mathlib','Drk')) for n in a['actual_imports'])
    assert all(set(r['axioms']) <= {'Classical.choice','propext','Quot.sound'} for r in a['rows'])
    counts=dict(sorted(Counter(','.join(sorted(r['axioms'])) or '[]' for r in a['rows']).items()))
    bind(Path(__file__))
    return pins,{'owned_count':a['owned_count'],'theorem_count':a['theorem_count'],'actual_import_count':len(a['actual_imports']),'axiom_distribution':counts,'module_counts':dict(sorted(Counter(r['module'] for r in a['rows']).items()))}
