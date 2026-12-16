from pathlib import Path
from collections import Counter
import hashlib,json,re
A=Path(__file__).resolve().parent;F=A.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
run=read(A/'result.json');assert run['status']=='passed' and run['exit_code']==0 and run['mathlib_or_drk_modules']==[]
assert run['inputs_sha256']==sha(A/'inputs.json') and '-DwarningAsError=true' in run['command']
assert all(run[k] for k in ['bound_files_unchanged','original_sources_artifacts_unchanged','all_imported_primary_artifacts_bound'])
raw=read(A/'full-graph.json');g={r['name']:r for r in raw};assert len(raw)==len(g)==883
edges={n:set(r['dependencies'])|set(r['type_references'])|set(r['body_references']) for n,r in g.items()}
assert all(ds<=g.keys() for ds in edges.values()) and all(r['kind']!='missing' for r in raw)
rows=read(A/'owned-axioms.json')['rows'];owners={r['name']:r for r in rows};mods={r['module'] for r in read(F/'uniqueness-source-cohort.json')['modules']}
assert len(owners)==len(rows)==50 and set(owners)==set(read(A/'compiled-inventory.json'))
assert set(owners)=={n for n,r in g.items() if r['module'] in mods}
ax={n for n,r in g.items() if r['kind']=='axiom'};assert ax<={'propext','Quot.sound'}
def closure(n):
    seen=set();todo=[n]
    while todo:
        m=todo.pop()
        if m not in seen:seen.add(m);todo.extend(edges[m])
    return seen
cs={n:closure(n) for n in owners}
O='Concise.NativeJointOutputUniquenessCertificate.';R='Concise.NativeJointRelationUniquenessCertificate.';M='Concise.NativeJointUniquenessMeaning.'
fixed={O+'certificate',O+'accepted',R+'certificate',R+'accepted',M+'fields_unique',M+'relation_unique'}
banned_modules={'NativeJointCompanionCertificate','NativeJointAdjointCertificate','NativeJointFiniteAdjointCertificate','NativeJointOutputExistenceCertificate','NativeJointSpecificationCertificate','NativeJointComplexRules','NativeJointScalarReflectionCore','NativeJointScalarReflectionSemantics'}
gates={}
for n,r in owners.items():
    reached=cs[n];measured=ax&reached;hits=fixed&reached
    assert measured==set(r['builtin_axioms'])==set(r['memoized_axioms']) and r['equal']
    assert not any(g[m]['module'].startswith(('Mathlib','Drk')) or g[m]['module'] in banned_modules for m in reached)
    allowed=set()
    if n.startswith(O):
        if n in [O+'certificate',O+'accepted']:allowed.add(O+'certificate')
        if n==O+'accepted':allowed.add(O+'accepted')
    elif n.startswith(R):
        # These raw builder paths specialize the actual Output certificate.
        allowed.add(O+'certificate')
        if n in [R+'certificate',R+'accepted']:allowed.add(R+'certificate')
        if n==R+'accepted':allowed.add(R+'accepted')
    elif n==M+'fields_unique':allowed={M+'fields_unique',O+'certificate',O+'accepted'}
    elif n==M+'relation_unique':allowed={M+'relation_unique',R+'certificate',R+'accepted',O+'certificate'}
    assert hits<=allowed,(n,hits,allowed)
    if r['module']!='NativeJointUniquenessMeaning':assert measured==set(),n
    gates[n]={'module':r['module'],'kind':r['kind'],'axioms':sorted(measured),'full_dependency_count':len(reached),'fixed_providers_expected_present':sorted(hits),'fixed_providers_forbidden_absent':sorted(fixed-hits),'no_scalar_geometry_source_suppliers':True}
for n in [M+'fields_of_accepted',M+'relation_of_accepted']:
    assert not fixed&cs[n],n
assert O+'certificate' in cs[R+'certificate'] and O+'accepted' not in cs[R+'certificate']
assert O+'accepted' not in cs[R+'accepted']
spec={}
def add(n,required=(),direct=(),empty=False):spec[n]={'required':list(required),'direct_body':list(direct),'empty_axioms_required':empty}
add(O+'certificate',[O+'body',O+'contentAtIndex',O+'contentWithRows','Concise.NativeJointCertificateBuilders.specialize'],empty=True)
add(O+'contentAtIndex',[O+'contentWithRows','Concise.NativeJointSentence.generated'],empty=True)
add(R+'toShared',['Concise.NativeJointCertificateBuilders.specialize',R+'companionUnique','Concise.NativeJointSentence.outputFields'],empty=True)
add(R+'certificate',[R+'withCompanions',R+'toShared',O+'certificate'],empty=True)
for P in [O,R]:
    add(P+'accepted',[P+'certificate','Concise.NativeJointExtensible.check'],empty=True)
    add(P+'builder_succeeded',[P+'body'],empty=True)
    add(P+'sentence_well_formed',[P+'sentence','Concise.NativeJointSyntax.wellFormed'],empty=True)
for name in ['fields_elaborates','relation_elaborates','fields_meaning','relation_meaning','rules_sound']:
    add(M+name)
add(M+'fields_of_accepted',[M+'fields_meaning',M+'rules_sound','Concise.NativeJointExtensible.check_sound'],[M+'fields_meaning',M+'rules_sound','Concise.NativeJointExtensible.check_sound'])
add(M+'relation_of_accepted',[M+'relation_meaning',M+'rules_sound','Concise.NativeJointExtensible.check_sound'],[M+'relation_meaning',M+'rules_sound','Concise.NativeJointExtensible.check_sound'])
add(M+'fields_unique',[M+'fields_of_accepted',O+'certificate',O+'accepted'],[M+'fields_of_accepted',O+'certificate',O+'accepted'])
add(M+'relation_unique',[M+'relation_of_accepted',R+'certificate',R+'accepted'],[M+'relation_of_accepted',R+'certificate',R+'accepted'])
routes={}
for n,s in spec.items():
    assert set(s['required'])<=cs[n],(n,set(s['required'])-cs[n])
    assert set(s['direct_body'])<=set(g[n]['body_references']),n
    assert not s['empty_axioms_required'] or not gates[n]['axioms']
    routes[n]={**s,**gates[n]}
headers={}
for module in mods:
    names=re.findall(r'^theorem (\w+)',(F/(module+'.lean')).read_text(),re.M)
    headers[module]=names
    assert all('Concise.'+module+'.'+n in owners for n in names)
summary={'status':'passed','source_cohort_sha256':sha(F/'uniqueness-source-cohort.json'),'audit_result_sha256':sha(A/'result.json'),'modules':3,'owned_count':50,'owned_theorems':15,'source_theorem_headers':sum(map(len,headers.values())),'full_graph_nodes':883,'all_owned_routes':50,'selected_routes':len(routes),'actual_imported_modules':2064,'axiom_distribution':dict(Counter(','.join(sorted(r['builtin_axioms'])) or '[]' for r in rows)),'all37_raw_certificate_owners_empty_axioms':True,'arbitrary_accepted_roots_fixed_independent':True,'relation_raw_certificate_uses_output_raw_certificate_not_acceptance':True,'scope':'Pure logical whole-output uniqueness under shared companion and generated input, plus relation uniqueness given universal companion uniqueness; exact generic meanings for arbitrary ScalarOps and arbitrary/empty Index. No full joint existence/acceptance or primitive uniqueness claim. Fresh all-owned audit has no Mathlib/Drk/scalar-reflection imports or target-source theorem suppliers.','main_written':False,'original_written':False}
for f,obj in [('fixed-provider-inventory.json',sorted(fixed)),('all-owned-route-gates.json',gates),('route-specs.json',spec),('routes.json',routes),('source-theorem-headers.json',headers),('summary.json',summary)]:
    (A/f).write_text(json.dumps(obj,indent=2)+'\n')
print(json.dumps(summary))
