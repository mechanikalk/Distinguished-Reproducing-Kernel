from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;B=D.parent;read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();bound={};maps=[]
for directory in ['audit','equivalence-audit','combined-audit']:
 home=B/directory
 for name in ['result.json','inputs.json','owned-axioms.json','owned-expression-fingerprints.json','full-graph.json']:
  p=home/name;bound[str(p)]=sha(p)
 assert read(home/'result.json')['status']=='passed' and read(home/'result.json')['exit_code']==0
 maps.append(({r['name']:r for r in read(home/'owned-axioms.json')['rows']},{r['name']:r for r in read(home/'owned-expression-fingerprints.json')},{r['name']:r for r in read(home/'full-graph.json')}))
old,eq,now=maps;resolution=read(D/'generated-variant-resolution.json');shared=set(old[0])&set(eq[0]);assert len(shared)==35 and set(now[0])==set(old[0])|set(eq[0]) and len(now[0])==352
assert set(resolution['rows'])==shared;changed=[];nonshared=0
for n in sorted(now[0]):
 base=old if n in old[0] else eq
 if n not in shared:
  assert all(now[i][n]==base[i][n] for i in range(3));nonshared+=1;continue
 v=resolution['rows'][n]
 assert v['first_expression']==old[1][n] and v['equivalence_expression']==eq[1][n] and v['actual_expression']==now[1][n]
 assert v['first_graph_row']==old[2][n] and v['equivalence_graph_row']==eq[2][n] and v['actual_graph_row']==now[2][n]
 assert v['actual_axioms']==now[0][n]==old[0][n]
 assert {k:x for k,x in now[0][n].items() if k!='module'}=={k:x for k,x in eq[0][n].items() if k!='module'}
 for key in ['type_expr_structural_hash','universe_parameters']:assert old[1][n][key]==eq[1][n][key]==now[1][n][key]
 def graph(m):return {k:x for k,x in m[2][n].items() if k!='module'}
 first=now[1][n]==old[1][n] and graph(now)==graph(old);second=now[1][n]==eq[1][n] and graph(now)==graph(eq)
 assert first or second
 assert v['actual_fingerprints_and_refs_match_first']==first and v['actual_fingerprints_and_refs_match_equivalence']==second
 assert v['actual_type_universe_kind_axioms_match_both'] and v['actual_owner']==now[0][n]['module'] and v['first_owner']==old[0][n]['module'] and v['equivalence_environment_owner']==eq[0][n]['module']
 if not first:changed.append(n)
assert nonshared==317 and len(changed)==13 and changed==resolution['shared_body_variant_changed_from_first_names']
for p in [D/'generated-variant-resolution.json',D/'verify_variants.py']:bound[str(p)]=sha(p)
r={'status':'passed','inputs_sha256':bound,'actual_combined_owned':352,'shared_names':35,'nonshared_fingerprint_graph_owner_axiom_correspondence':317,'shared_type_universe_kind_axiom_correspondence':35,'first_body_variant_changed_count':13,'changed_generated_names':changed,'all_actual_rows_match_a_previously_audited_variant':True,'scope':'Structural fingerprints and exact direct reference rows, not raw expression/body preservation or alpha-equivalence.'};p=D/'variant-verification.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(sha(p))
