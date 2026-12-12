from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;J=D.parent.parent;C=J/'certificates'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
cohort=C/'adjoint-finite-source-cohort.json'
assert sha(cohort)=='8bdc4a71e28664e3348ed622e34a77004edf24f6c9f4f8a1bfd027b906db2152'
co=read(cohort);assert len(co['modules'])==9
reviewed={str(cohort):sha(cohort)}
for row in co['modules']:
    for key in ['source','artifact','build_result','lean_path']:
        p=Path(row[key]);assert sha(p)==row[key+'_sha256'];reviewed[str(p)]=sha(p)
    br=read(Path(row['build_result']));inp=Path(row['build_result']).with_name('inputs.json')
    assert br['exit_code']==0 and br['bound_inputs_unchanged'] and '-DwarningAsError=true' in br['command']
    assert br['source_sha256']==row['source_sha256'] and br['artifact_sha256']==row['artifact_sha256']
    assert sha(inp)==br['inputs_sha256']==row['build_inputs_sha256']
    assert read(inp)[row['source']]==row['source_sha256']
    reviewed[str(inp)]=sha(inp)

# Independent expansion of the Hermitian adjoint identity over a commutative
# integer star-polynomial ring. This checks the explicit coordinate ordering,
# conjugations and coefficient placement, not just the declared theorem name.
def add(p,q):
    out=p.copy()
    for m,c in q.items():out[m]=out.get(m,0)+c
    return {m:c for m,c in out.items() if c}
def mul(p,q):
    out={}
    for m,c in p.items():
        for n,d in q.items():
            k=tuple(sorted(m+n));out[k]=out.get(k,0)+c*d
    return {m:c for m,c in out.items() if c}
def star(p):
    return {tuple(sorted((x,not b) for x,b in m)):c for m,c in p.items()}
def atom(n):return {((n,False),):1}
a,b,c,d,z0,z1,w0,w1=map(atom,['a','b','c','d','z0','z1','w0','w1'])
lhs=add(mul(z0,star(add(mul(a,w0),mul(b,w1)))),mul(z1,star(add(mul(c,w0),mul(d,w1)))))
rhs=add(mul(add(mul(star(a),z0),mul(star(c),z1)),star(w0)),mul(add(mul(star(b),z0),mul(star(d),z1)),star(w1)))
assert lhs==rhs and len(lhs)==4
wrong=add(mul(add(mul(a,z0),mul(b,z1)),star(w0)),mul(add(mul(c,z0),mul(d,z1)),star(w1)))
assert lhs!=wrong
for p in [J/'finite/checkpoint/manifest.json',D/'combined-rule-source-review.json',D/'scalar-reflection-structural-source-review.json']:
    reviewed[str(p)]=sha(p)
report={'status':'passed-independent-adjoint-finite-source-review','unresolved':[],
 'review_helper_sha256':sha(Path(__file__)),'reviewed_files':reviewed,
 'module_count':9,'independent_coordinate_polynomial_identity':True,
 'checks':[
 'CertificateBuilders mapRule preserves every logical constructor and maps only extension payloads. specialize elaborates arguments in the actual context, uses typed capture-avoiding substitution, and emits ordinary universal eliminations. Neither builder confers acceptance; resulting complete raw proofs are checked again.',
 'The pointwise sentence universally quantifies both Boolean faces, four arbitrary matrix entries and both entire points. ApplyAdjoint uses the conjugate transpose with the correct b/c placement. The four-term coordinate identity independently expands exactly; ordinary matrix transfer does not.',
 'The pointwise raw certificate obtains both Boolean branches through the generic booleanCases rule. Generic normalization removes only literal pair projections/constant branches. Reflection proves an unguarded polynomial identity, then generic congruence propagates it through cubes and total inverse. No matrix unitarity, nonzero denominator, pole exclusion or imported adjoint conclusion is assumed.',
 'The finite sentence literally sums over a mapped list of coefficient/point rows on the left and over the same original rows on the right. It universally quantifies every finite row list, including empty lists, all coefficients and arbitrary matrices/faces.',
 'Inside the row binder, the pointwise closed raw certificate is remapped into the tagged union and rechecked after exact specialization. Ordinary equality substitution multiplies by that row coefficient. Generic normalization aligns the explicit terms, preserving the coefficient and label order.',
 'The sumMap rule first fuses mapping with summation using capture-safe substitution. sumCongruence then requires an explicit universal equality proof for the fused and target bodies, supplied by allIntro of the checked pointwise proof. It does not accept a selected-row proxy or a target theorem name.',
 'getD/fallback branches in proof construction are never trusted: the final full-sentence kernel checks enforce the desired formula. Negative checks reject the ordinary-matrix target and a missing universal pointwise proof.',
 'Both meaning modules prove exact cached elaboration and whole-sentence equivalence for arbitrary ScalarOps, including actual map then right fold for finite rows. Those equivalences alone assert no algebraic truth.',
 'Both full_of_accepted endpoints use arbitrary accepted raw proofs with independently sound tagged rules under an explicit ComplexInterpretation. Only their full endpoints supply fixed constructed certificates. Actual complex corollaries use the defined ULift interpretation; the pointwise concrete theorem includes both faces and total inverse.',
 ],
 'scope':'Independent nine-module source/math review, exact strict build/source/artifact lineages and coordinate polynomial replay only. Full owned AX/TYPE/BODY supplier audit is separately owned by direct_scope; no duplicate Lean execution or blanket axiom claim. These prove pointwise and finite-row adjoint sub-sentences, not an accepted proof of the complete joint Specification or datum-derived scalar/logic foundations.'}
out=D/'adjoint-finite-certificate-source-review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'review':str(out),'sha256':sha(out),'modules':9}))
