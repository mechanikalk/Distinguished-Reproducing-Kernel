# Signed Gram measurements from the return datum

The [main result](HistoricalGramRecovery.lean#L90) and the
[projection result](HistoricalGramProjection.lean#L102) take the
[current relational return datum](../work-intrinsic-return-contact-projection/ReturnContactDatum.lean#L39)
as their only mathematical hypothesis. They recover a chart together with the
bridge to the input. All results apply to **both signs** of the chart's form.
The proofs use the chart's own addition, multiplication and adjoint relations.

## What the calculation proves

Write \(u=H(x,x), v=H(y,y), a=H(x,y), b=H(y,x)\), \(D=uv\) and \(C=ab\).
The exact [domain](HistoricalGramRecovery.lean#L40) is \(u\ne0\) and \(v\ne0\).
The [Gram theorem](HistoricalGramRecovery.lean#L55) identifies the recovered
metric on that domain by two independent equations

\[
    qD=D-C,\qquad tD=C.
\]

Here \(q\) denotes quadrance and \(t\) spread. Their sum is absent from
the [quotient predicate](HistoricalGramLaws.lean#L39). Right distributivity
and cancellation recover the [unit sum](HistoricalGramLaws.lean#L45).
The readings are unique. [Each is self-adjoint](HistoricalGramRecovery.lean#L74)
and \(t=0\) exactly when \(H(x,y)=0\).

The [coefficient calculation](HistoricalGramProjection.lean#L64)
needs only \(v\ne0\) until the final division. It gives a unique \(k\)
with \(kv=a\), its adjoint \(l\) with \(vl=b\), and self-adjoint
quantities \(m,r\) satisfying

\[
    m=kb=al,\quad m+r=u,\quad mv=C,\quad rv=D-C.
\]

In the usual projection expansion \(m\) is the discarded norm and \(r\)
the retained norm. For \(u\ne0\) Lean proves the chart metric is equivalent
to \(qu=r,\;tu=m\). This part uses the pole norm cancellation a second time.

## Comparison with the historical ledger

[QuadranceSpread.lean](../../Concise/QuadranceSpread.lean#L117) contains the
old complex statements. The chart calculation recovers the scalar relations
in `projected_norm`, `discarded_norm`, `quadrance_gram_formula`,
`pointLineSpread_eq_pairEta`, `quadrance_eq_one_sub_pairEta`,
`quadrance_add_spread`, `pointLineSpread_zero_iff` and the on-domain
part of `readouts_star`. The scalar \(k\) solves the incidence equation.
A projected vector in the old homogeneous complex space, the identification
with Mathlib's complex numbers, and the old totalized off-domain divisions
are outside this proof. **No literal historical entry is marked closed.**

[The signature comparison](signature-check.tsv) checks all 2,435 outstanding
reports against the current projection replay and the earlier reports with
empty axiom lists. Removing report name headers and normalizing whitespace
gives no identical printed theorem bodies. This is a textual screen.
Printed types can omit arguments, use different binders or differ by
definitional equality. The script makes no claim of semantic inequivalence.

The first applicable category gives the following disjoint counts.

| Printed signature feature | Open names |
|---|---:|
| Mentions an unreplayed qualified Concise or Drk name | 2,205 |
| Mentions Complex or Real | 69 |
| Generated simplifier declaration | 158 |
| Other | 3 |

The three remaining names concern continuity of the identity, a coordinate
subspace proof helper and uniqueness of a solution. Among the 130 entries
whose only earlier axiom was `propext`, 124 are simplifier helpers and six
are generated constructor injectivity equalities. A proof of logical
equivalence does not by itself establish their equality of propositions.

## Verification

Run `python3 -B ledger.py` to compare the [historical types](../work-intrinsic-return-contact-projection/prior/historical-types.json.gz)
and the current projection audit against the saved table. Run
`python3 -B replay_gram.py` to reproduce [the kernel log](gram-replay.log),
[the input](gram-input.txt) and [the verified names](gram-names.json).
The script elaborates the local sources together using upstream object
files, then replays the dependency closure of every listed declaration in
a fresh empty trust-zero kernel. It also checks that a corrupted proof is
rejected. This replay is scoped to these theorems and their dependencies.
The ledger supplies no proof term. Both scripts have `--save` to refresh
their receipts.

