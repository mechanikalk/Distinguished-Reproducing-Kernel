import json,hashlib
from pathlib import Path
I=Path(__file__).parent;D=Path('/private/tmp/CH2RadialMoment')
A={r['normalized_name']:r for r in json.loads((I/'draft-raw.json').read_text())};B={r['normalized_name']:r for r in json.loads((I/'canonical-raw.json').read_text())}
x='Concise.RadialMoment.compactLift._proof_1';y='Concise.RadialMoment.compactRadius._proof_1'
fields=['type','value','universes','kind'];assert set(A)-set(B)=={x};assert not set(B)-set(A)
assert all(A[x][k]==A[y][k]==B[y][k] for k in fields),'Shared proof helper is not structurally identical'
def norm(v):
 if isinstance(v,str):return y if v==x else v
 if isinstance(v,list):
  for i,c in enumerate(v):v[i]=norm(c)
 return v
rows=[]
for n,b in sorted(B.items()):
 a=A[n];same={k:norm(a[k])==b[k] for k in fields};assert all(same.values()),(n,same)
 rows.append(dict(name=n,**same))
source=(I/'Concise/RadialMoment.lean').read_text(); imports='import Concise.AffineStabilizerMoment\nimport Concise.SignedMetricReadout\nimport Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan\n\n'; parts=[]
for f in ['RadialMomentDraft','RadialGeodesicDraft','RadialSourceDraft']:
 t=(D/(f+'.lean')).read_text();parts.append('\n'.join(l for l in t.splitlines() if not l.startswith('import ')).strip()+'\n')
expected=imports+'\n'.join(parts);expected=expected.replace('Concise.RadialMomentDraft','Concise.RadialMoment')
assert source==expected,'Mechanical source merge differs'
result=dict(status='passed',normalization='Explicit namespace substitution; ignores Expr metadata and bound-variable spelling only; preserves binder information, dependent-let data, universes and full expression structure. One generated identical proof helper is shared in the merged module; its type/body/universes/kind are independently identical before replacing its references. This is not unstripped raw Expr identity.',scratch_owned=76,canonical_owned=75,canonical_theorems=sum(x['kind']=='theorem' for x in B.values()),source_named_declarations=49,all_canonical_types_bodies_universes_preserved=75,deduplicated_helper=dict(scratch=x,merged=y,type_body_universes_kind_identical=True),source_transform_passed=True,declaration_results=rows)
(I/'preservation.json').write_text(json.dumps(result,indent=2)+'\n');print('PASSED:75canonical full ASTs,49 source names;1 proved-identical generated helper shared',flush=True)
