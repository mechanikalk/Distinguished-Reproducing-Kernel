# Can the three quadratic readings recover their own motion?

[General result](ParticleCovarianceReturn.lean#L30) · [Common frame](ParticleCovarianceFrame.lean) · [Closed example](ParticleCovarianceModel.lean)

The ordered triple determines its complementary motion. The two ratios
measured against the transported first reading stay $-1/3$ and $2/3$.
The equation for the motion can be read directly from the three area
maps exactly when their ordered product survives.

## Start with the same input

The public theorem takes [one positive entry and the two local return
equalities](../../polarization/RHPolarSelection.lean#L46). For every
admitted unit it uses the same solution, the two kernel faces, the two
primitive readings $A,B$ and either order of the [critical pair](../factors/README.md)
$a,b$. The two complementary motions satisfy $R+S=1$ and $S=R^{-1}$.
The gains on $A,B$ are $a,b$ for $R$ and $b,a$ for $S$, with $a+b=ab=1$.

Take any [exact triple](../mean/README.md) $H,I,J$. Here $I=H\circ R$,
$J=I\circ R$, $H=J\circ R$. Each quadratic has an area map determined by

$$
\Delta(L_H x,y)=H(x+y)-H(x)-H(y).
$$

Write $U=L_H,V=L_I,W=L_J$. The exact test requires $U$ to preserve
the compact kernel and $UV=W$, with the rightmost map acting first.
The theorem supplies a witness. It also includes the earlier
classification by the first value $i=H(e)$ with $2(3i\bar i)=1$.
All such endpoints occur. The claims below apply to every such triple.
They do not require one preferred endpoint. Equalities of points mean
agreement of rows. Equality of graphs tests every input.

## Two ways to recover the motion

Change every input by a compact kernel motion $T$ and write
$H_T=H\circ T$ and similarly for $I,J$. The graph of $R_T$ is given
by $T R_T=R T$. The [transport proof](ParticleCovarianceChange.lean)
constructs it, proves uniqueness up to graph equivalence and carries
both kernel actions and the sum $R_T+S_T=1$.

**Remove the sign ambiguity.** The [three graph comparisons](ParticleCovarianceSelect.lean)
alone allow exactly $R_T$ and $-R_T$ among compact kernel motions.
These are distinct, and each also preserves the partner kernel.
Only one admits a compact kernel motion as its complement. For a
motion with a complement, the complement is its inverse. If both
signs were allowed, the second sum would equal the negative of the
first. [Evaluating at the unit](ParticleCovarianceSign.lean) rules
this out. This argument works for every $T$.

**Compute the graph.** In the original frame the
[normalized mixed coefficient](ParticleCovarianceShift.lean) gives
$RU=US+1$. The [transport of the cyclic step](ParticleCovarianceCompute.lean)
gives $UR=RV$. Together these imply $R(U+V)=U+1$.
Evaluate this equation at $Ux$ and $Vx$. The [area identities](../rotations/ParticleRotationSigns.lean)
give $U^2=V^2=-1$ and $UV=-VU=W$. Adding cancels the mixed terms
on the left. The [result](ParticleCovarianceFormula.lean) is

$$
2R+U+V+W=1.
$$

For a change preserving signed area, the new motion is recovered from
the moved triple alone. For each $x$, its output is the unique row $y$
such that

$$
2y+L_{H_T}x+L_{I_T}x+L_{J_T}x=x.
$$

[Recovery](ParticleCovarianceRecover.lean) proves both directions,
including uniqueness when readings vanish. For [necessity](ParticleCovarianceNecessary.lean),
let $d$ be the multiplier of signed area under $T$. Applying $T$
to the new sum of the three area outputs gives $d$ times the old sum
at $Tx$. The old sum is $S-R$. At the shared input where $A=B=1$,
the two images differ since $a$ and $b$ are distinct. If the equation
recovers $R_T$, multiplication by $d$ fixes this nonzero difference.
Thus $d=1$.

| Question for the moved triple | Exact condition |
|---|---|
| Does one sign have a complementary kernel motion? | Always, for exactly one sign |
| Does the equation with the three area maps recover $R_T$? | $T$ preserves signed area |
| Is $L_{H_T}L_{I_T}=L_{J_T}$? | $T$ preserves signed area |
| Does $R_T$ equal the original $R$? | $T$ acts separately by unit gains on $A$ and $B$ |

The theorem supplies a change preserving signed area with $R_T\ne R$.
Thus keeping the old motion fixed would lose a genuine case.

## What survives in the two rows?

Pull both primitive readings through the same $T$. [Their products](ParticleCovariancePair.lean)
are exactly the pulled products. The two complementary motions of
$A_T B_T$ are exhausted by $R_T,S_T$ and the four gains on $A_T,B_T$
are unchanged. The [census comparison](ParticleCovarianceCensus.lean)
is an equivalence for the whole measurement. In particular
[the two values](ParticleCovarianceWeights.lean) follow for every $T$.

| Primitive tested against $A_T$ | Measured graph | Two-image gain | Thermal count | Contribution |
|---|---|---:|---:|---:|
| $A_T$ | $A_T^2$ | $a^2+b^2=-1$ | 3 | $-1/3$ |
| $B_T$ | $A_T B_T$ | $2ab=2$ | 3 | $2/3$ |

The count comes from the [projection census](../../thermodynamics/ThermalProjectionCensus.lean).
The reference and the motions move together. This comparison leaves
open which input a physical measurement holds fixed. The
[additive reading](../composition/README.md) extending the two values
on the primitives differs from the direct census on their products.

## Interpretation and limits

The [earlier manuscript](../../../papers/particles-compact-dual/tex/main.tex#L666)
motivates asking about two rows of three positions. The
[earlier spanning result](../mixing/README.md) gives six independent
coordinates for the two-input readings. Each row pairs one first
reading with the same three quadratics. Arbitrary combinations are
allowed, and changing the triple changes the basis. This proof
does not identify six individual particles, select a physical color
action or establish that the two contributions measure electric charge.
The census and the area equation can both be tested before adopting
any such interpretation.

## Verification

Run from the separate copy after the [rotation checks](../rotations/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B particles/covariance/check_covariance.py
python3 -B particles/covariance/test_covariance.py
```

The checker verifies the [saved inventory](../../verification/particle-covariance/summary.json).
Its `--prepared` option rebuilds the covariance modules and replays the
full dependency closures using matching prepared local modules.
`--replay` also rebuilds the earlier particle modules. Both use the
shared guard with one worker and 9,536 MiB limits on allocation and
resident memory. The [exact arithmetic tests](cases.py) exercise 142
changes in each orientation, including 22 preserving signed area.
These examples supply no proof terms.

### What the audit covers

The [replay log](../../verification/particle-covariance/replay.txt)
covers 14 new modules with 851 matching prepared upstream modules.
All 18 new theorems reported empty axiom lists. The kernel checked
8,027 declarations, including 6,512 full theorem statements. It rejected
a deliberately damaged existence proof. All three input domains matched
`polar_select`. The independent general replay checked 4,738 declarations
without `Nat` or the field construction. The covariance entry itself
uses 4,167 declarations. Its proof is independent of the closed example.
The peak sampled RSS was 1,317,136 KiB. The monitor also reported a
zero sample at the end of the necessary-condition check. The guard
completed successfully.

The [dependency controls](check_covariance.py) test both the inclusion
of the intermediate results and the separation of the sign, formula
and measurement proofs. The [negative tests](test_covariance.py) remove
each required edge, insert forbidden dependencies, add an input and
introduce a host axiom. All eight tests passed, including four exact
arithmetic checks. The earlier [thermal replay](../../verification/particle-rotations/thermal-replay.txt)
was reused for the standalone thermal inventory. The present replay
includes the thermal declarations reached by the new proofs.

The [dependency guidance](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#lean-is-the-checker)
still applies. In particular, case analysis on disjunctions distinguishes
the signs, existential elimination takes the available graph witnesses,
and conjunction and equivalence rules combine and transport the results.
No new host dependency beyond the locked selection is used by the
general theorem. Those inherited rules have yet to be replaced.
The [closed instance](ParticleCovarianceModel.lean) reaches the
pre-existing field construction through `polar_closed` and still
depends on its natural number implementation.
