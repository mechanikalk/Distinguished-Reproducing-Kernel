# Growth at two depths of one cubic

The general internal [BUBSD](../bsd-general/BUClaim.lean#L20) equality remains open.
This branch proves a restriction on cancellation for the existing coefficient
row. It also gives a direct consequence of independence for the complement
count in the prime cube. Start with [BMcResult](BMcReturn.lean#L25) and
[the return theorem](BMcReturn.lean#L70).

## Which choices are left?

Fix the equation, any admissible nonzero mask and the original row
$F=\mathrm{BUCoeff}(A,B,h)$. The existing [inversion theorem](../bsd-inversion/BIvJoint.lean#L24)
fixes the row from its normalized edges. At equal depths it gives equality
of the totals, and identifies the two tests separately. Its implications
are independence iff realization, and fading iff smallness of the signed
total. The proof still needs to identify realization with that smallness.
Changing representatives cannot resolve the question.

[The previous comparison](../bsd-prefix-descent/CONJUNCTIONS.md) explains
why a witness for both tests cannot be inferred from just one without a
further argument. The [coverage test](test_depth_excess.py) checks all 31
first meetings of the independence and fading tests, including those
hidden inside definitions. The [ten theorem types](../verification/bsd-depth-excess/review.txt#L301) that name
BUBSD directly put it on one side of an equivalence. These checks
describe the present proof graph. They cannot rule out a new deduction.

In the new proof the depths, finite exclusions and
multipliers are universally quantified. Their use introduces no selection
criterion for an equation, a point or a direction. The exclusions are
auxiliary restrictions of a row. The conclusions about the full row
keep the original mask.

## What the two depths force

Write $G$ and $H$ for the readings at depths $i$ and $j$.
Write $T_G(m)$ for the signed double running sum, $A_G(m)$ for the double
running sum of the magnitudes, and $C_G(m)=A_G(m)-|T_G(m)|$ for the
[exact cancellation](../bsd-cancellation/BClLate.lean#L21). The quantities
refer to the same endpoint and depth.

For $i\ne j$, fix any positive exclusion product $b$ and any count $k$.
[The pair theorem](BMcPair.lean#L28) chooses one of the two depths. On
that reading there are arbitrarily late $m$ with

$$
A_G(m)\ge (k+1)m^2,\qquad
|T_G(m)|>m^2\quad\text{or}\quad C_G(m)\ge k m^2 .
$$

Here $G$ denotes the chosen reading. [The same alternative](BMcPeaks.lean#L25)
holds on that depth after omitting the primes of any divisor of $b$.
The depth can depend on $b,k$. It is fixed before the divisor and the
lower cutoff for $m$. The endpoints may differ across omissions. In
particular two distinct depths cannot both have eventually bounded
$A_G(m)/m^2$.

For $i<j$, a single negative entry of $H$ implies the stronger conclusion

$$
\forall k,\quad
(\forall b\,\exists m\ge b,\ C_G(m)\ge k m^2)
\quad\text{or}\quad
(\forall b\,\exists m\ge b,\ C_H(m)\ge k m^2).
$$

[The proof](BMcCancel.lean#L57) uses [the earlier divisor lemma](../bsd-uniform-loss/BUlDown.lean)
to find a negative entry in $G$ at a divisor of the original index $d$.
It applies the pair theorem with exclusion product $d$ and multiplier
$k d^2$. At the chosen depth the [sign reversal](../bsd-negative/BNgRough.lean)
turns the restricted unsigned total into loss on the full row. The factor
$d^2$ covers the change of endpoint. The existing [axis theorem](../bsd-uniform-loss/BUlAxis.lean#L21)
supplies the negative entry for every such pair when $A=0$ or $B=0$.
For any nonsingular equation [fading at the later depth](../bsd-depth-mass/BMdNegative.lean#L22)
also supplies it. No fading assumption on the earlier depth is needed.

## Independence and the same count

[The pick theorem](BMcMark.lean#L63) starts from
[BUIndependent](../bsd-general/BUChain.lean#L26) at depth $j$.
It fixes one pick before the prime. Away from finitely many primes,
let $c$ count the [unmarked hits](../bsd-removal/BVList.lean) on the
corresponding grid. The [existing column identity](../bsd-spacing/BSpMarked.lean)
gives $c+x=p$ with $x=H(p)$. [The new test](BMcMark.lean#L23)
uses that very entry. At each such prime at least one alternative holds.

* $c<p$ and $p\le j^2+x^2$.
* The entry of $H$ at $p$ or $p^2$ is negative. For every $i<j$ and
  every $k$ the two depths then satisfy the cancellation disjunction above.

Thus if both depths fail the cancellation test for a single multiplier,
every remaining prime has a strictly positive gap with $x^2\ge p-j^2$.
The prime restriction comes from [the square recurrence](../bsd-negative/BNgSquare.lean).
The column identity suffices here. Fading is absent from the pick theorem.
The converse from marks to new independent directions remains unsupported.

## Where the growth comes from

The formulas below abbreviate relations on counts. The proofs use common
clearings for the displayed reciprocal sums.

1. [At each prime](BMcChoose.lean#L40) the two entries are $F(p)+i$
   and $F(p)+j$. They cannot both vanish. Split a finite period according
   to this test. Its count of surviving positions factors, so one depth
   has [a period](BMcChoose.lean#L56) $t$ whose prime entries are all
   nonzero and whose fraction of surviving positions is as small as requested.
2. For each retained prime $p\ge 2(i^2+i+4)$ at depth $i$, a nonzero
   entry gives [the bound](BMcSize.lean#L20)
   $p|G(p)|+|G(p^2)|\ge 2p-(i^2+i+1)$.
   [The scan](BMcSlice.lean#L23) counts $a,pa,p^2a$ separately with
   $p$ absent from $a$. These three sets of indices are disjoint.
3. Let $U_s(x)$ sum $1/a$ and $V_s(x)$ sum $|G(a)|/a$ up to $x$ on
   indices coprime to a fixed $s$. If $m$ positions through $t$ are
   coprime to $t$, [induction on the prime factors](BMcInduct.lean#L21)
   yields [the comparison](BMcAt.lean#L22)
   $t U_s(x)^2\le m(2V_s((tx)^2))^2$.
   The proof fixes $s$ large enough for both depths and the requested
   omissions before selecting $t$.
4. [The first scan](BMcWitness.lean) must reach the requested linear
   multiple arbitrarily late. [Doubling its endpoint](BMcLoss.lean#L19)
   gives the quadratic lower bound on the double sum of magnitudes.
   Subtract the actual signed magnitude at that endpoint to read the loss.

## What remains open

Large loss can coexist with a large signed remainder. Fading demands
$M |T_G(n)|\le n^2$ for each fixed positive $M$ at **every** sufficiently
late $n$. An assertion about arbitrarily late indices has different
quantifiers. The unchanged [one-step equivalence](../bsd-general/BUClaim.lean#L32)
still requires the signed estimate at depth zero and the equivalence of
the next estimate with a genuine enlargement of the preceding span.
No assertion here assumes that an external elliptic lattice or a
classical analytic reference supplies either step.

### One finite comparison

For $y^2=x^3-x+1$ at $m=1000$, the [existing coefficient reader](../bsd-general/readings.py)
gives these [exact totals](../verification/bsd-depth-excess/readings.txt).

| Depth | Unsigned $A$ | Signed $T$ | Cancelled $A-\lvert T\rvert$ |
| --- | ---: | ---: | ---: |
| 1 | 3,801,317 | −1,607 | 3,799,710 |
| 3 | 13,466,408 | 5,231,298 | 8,235,110 |

Both losses exceed three squares. Only the first signed magnitude is below
one square at this endpoint. One endpoint cannot establish fading or its failure. The [finite checks](readings.py) also exercise the two
branches of the prime test, the disjoint indices and the change of endpoint
for negative multipliers. They supply no data to the Lean proofs.

## Verification

The [guarded build](../verification/bsd-depth-excess/build.txt) checks 27 new
Lean files and 47 axiom reports. The [closed instance](BMcModel.lean) uses
the concrete model through polar_closed. The general return theorem begins
at the [original input](../polarization/RHPolarSelection.lean#L46) and
records the comparison only after proving it. The only import from the
earlier project is BPzReturn. The general proof uses 8,399 declarations,
including 6,795 theorems. It uses neither Lean natural numbers nor the
concrete field model. As in the preceding branch, it retains 82 host
declarations, 14 project primitives and 13 generated recursors. The [checker](check_depth_excess.py) compares
every inherited declaration and proof in the shared closure with the
previous ledger, excluding the two replaced wrappers.

The [kernel replay](../verification/bsd-depth-excess/replay.txt) and
[inventory](../verification/bsd-depth-excess/summary.json) cover the compiled
dependencies. The replay verified 2,243 compiled modules, matched the
three binder domains against polar_select and checked 11,651 declarations
including 9,236 theorem statements. It also rejected a corrupted proof
of bmc_return. The [joint review](../verification/bsd-depth-excess/review.txt#L387)
follows statement dependencies through definitions and reports proof
dependencies separately. In particular, [the proof of bmc_pick](../verification/bsd-depth-excess/review.txt#L1319)
uses neither BOThin nor BOFades. [The pair proof](../verification/bsd-depth-excess/review.txt#L1313)
uses neither of those predicates and does not use BUIndependent. The complete return
theorem also carries forward the earlier conditional results and explicitly
uses fading in one of the cases supplying a negative entry.

The [regression tests](../verification/bsd-depth-excess/tests.txt)
check the unchanged goal, bindings to the same coefficient and loss,
required direct proof dependencies, detection of added premises and
finite examples. The [datum controls](../verification/bsd-depth-excess/audit.txt)
cover the locked input and thermal checks.

Run from the project root. The first command supplies the hash-checked
objects for the second. Both use the shared Lean guard.

```sh
python3 -B bsd-depth-excess/check_depth_excess.py --build
python3 -B bsd-depth-excess/replay_checked.py
python3 -B bsd-depth-excess/test_depth_excess.py -v
python3 -B bsd-depth-excess/review_depth_excess.py
python3 -B bsd-depth-excess/readings.py
```
