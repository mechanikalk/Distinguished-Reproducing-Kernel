from pathlib import Path
import hashlib
import json

D = Path(__file__).resolve().parent
J = D.parent.parent
C = J / 'certificates'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
cohort = C / 'companion-source-cohort.json'
assert sha(cohort) == 'c5bf06ce038ed2a0b28132d314ffc49794187996023f626cc4663445d6ac8c22'
co = read(cohort)
reviewed = {str(cohort): sha(cohort)}
assert len(co['modules']) == 4
for row in co['modules']:
    for key in ('source', 'artifact', 'build_result', 'lean_path'):
        p = Path(row[key])
        assert sha(p) == row[key + '_sha256'], (p, 'pin')
        reviewed[str(p)] = sha(p)
    result = read(Path(row['build_result']))
    inp = Path(row['build_result']).with_name('inputs.json')
    assert sha(inp) == row['build_inputs_sha256'] == result['inputs_sha256']
    assert result['exit_code'] == 0 and result['bound_inputs_unchanged']
    assert '-DwarningAsError=true' in result['command']
    assert result['source_sha256'] == row['source_sha256']
    assert result['artifact_sha256'] == row['artifact_sha256']
    assert read(inp)[row['source']] == row['source_sha256']
    reviewed[str(inp)] = sha(inp)

# Independent commutative integer-polynomial check of the four explicit ideal
# certificates. Conjugates are independent atoms, so these identities need no
# unmentioned conjugation simplification or unit-phase assumption.
def add(p, q):
    out = p.copy()
    for m, c in q.items():
        out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}
def neg(p): return {m: -c for m, c in p.items()}
def sub(p, q): return add(p, neg(q))
def mul(p, q):
    out = {}
    for m, c in p.items():
        for n, d in q.items():
            k = tuple(sorted(m + n))
            out[k] = out.get(k, 0) + c*d
    return {m: c for m, c in out.items() if c}
def atom(n): return {(n,): 1}
a, b, ac, bc, delta, x, y = map(atom, ['a', 'b', 'star_a', 'star_b', 'delta', 'x', 'y'])
one = {(): 1}
unit = sub(add(mul(ac, a), mul(bc, b)), one)
orth = add(mul(ac, x), mul(bc, y))
det = sub(sub(mul(a, y), mul(b, x)), delta)
wx, wy = neg(mul(delta, bc)), mul(delta, ac)
identities = {
    'existence_orthogonal': add(mul(ac, wx), mul(bc, wy)) == {},
    'existence_determinant': sub(sub(mul(a, wy), mul(b, wx)), delta) == mul(delta, unit),
    'uniqueness_first': sub(x, wx) == add(add(mul(neg(x), unit), mul(a, orth)), mul(neg(bc), det)),
    'uniqueness_second': sub(y, wy) == add(add(mul(neg(y), unit), mul(b, orth)), mul(ac, det)),
}
assert all(identities.values())
wrong = add(add(mul(neg(x), unit), mul(a, orth)), mul(bc, det))
assert sub(x, wx) != wrong and mul(delta, unit) != {}
report = {
    'status': 'passed-independent-companion-source-scope-review',
    'unresolved': [],
    'reviewed_files': reviewed,
    'review_helper_sha256': sha(Path(__file__)),
    'polynomial_identities': identities,
    'checks': [
        'The raw sentence quantifies the whole scalar pair u and arbitrary scalar delta, assumes precisely norm(u)=1, and concludes existence of one pair mu satisfying both equations plus equality of every other satisfying pair. Delta is not assumed unit or nonzero.',
        'The witness is (-delta*star(b), delta*star(a)). Existence uses the actual unit hypothesis; uniqueness selects unit, orthogonality, determinant in the exact hypothesis-index order [3,1,0]. Four commutative integer-polynomial identities independently replayed.',
        'The certificate is composed from the generic all/ex/imp/conjunction/equality rules and scalar ideal reflection. Equality substitution transports both projections of the actual pair witness. Product extensionality establishes equality of the whole pair, not only one coefficient.',
        'Construction-only free variable 999 is abstracted into the scalar transport template. Existing de Bruijn variables are shifted by the generic abstraction operation; all final accepted formulas are closed and well formed.',
        'Kernel computation accepts the entire certificate. The strict checks reject a sign-corrupted uniqueness coefficient and a correctly sized premise-free determinant attempt. These are checker rejection claims, not completeness assertions.',
        'The cached typed sentence has an exact elaboration theorem; getD falsity is unreachable. Its meaning equivalence is generic for arbitrary ScalarOps and does not itself assert truth.',
        'full_of_accepted accepts an arbitrary raw proof, uses the generic scalar-rule soundness theorem and the exact sentence meaning equivalence, and exposes ComplexInterpretation explicitly. Only full supplies the fixed constructed certificate.',
        'The actual complex corollary uses the separately proved ULift complex interpretation and transports existence, both equations and whole-pair uniqueness through up/down. It does not invoke an old companion theorem.',
    ],
    'scope': 'Independent four-module source/math review, four exact strict build lineages, and separate polynomial coefficient replay. No duplicate Lean sweep or all-owned axiom/dependency claim. Complex/scalar/Lean foundations remain; this companion sub-sentence is not yet a checked certificate for the complete joint Specification or a joint solution member.',
}
out = D / 'companion-certificate-source-review.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'review': str(out), 'sha256': sha(out), 'identities': identities}))
