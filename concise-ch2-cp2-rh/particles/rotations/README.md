# What can act on the three quadratic coordinates?

[Public theorem](ParticleRotationReturn.lean#L31) · [Joint comparison](ParticleRotationFrame.lean) · [Closed example](ParticleRotationModel.lean)

The same three coordinates admit two different tests. The **ordered
product** allows motions whose order matters. Requiring the **original
cycle** as well forces commuting motions. An explicit example separates
these tests at every admitted unit, for either ordering of the critical
pair and for every exact triple.

## One example on all three coordinates

Use the [two primitive readings](../diagonal/README.md) $A,B$ of the
common frame. The [complementary motion](../factors/README.md) $R$ has
gains $a,b$ on them, where $a+b=ab=1$. Take an [exact cycle](../mean/README.md)
$H,I,J$. The first area map $U=L_H$ is already part of the product
equation. Compare what the two motions do to the three quadratic graphs.

| Pull back along | $H$ becomes | $I$ becomes | $J$ becomes |
|---|---|---|---|
| $R$ | $I$ | $J$ | $H$ |
| $U$ | $H$ | $-I$ | $-J$ |

Their order can be read at one point. At the marked unit $e$,

$$
 H(UR e)=I(e),\qquad H(RU e)=-I(e).
$$

The [two values differ](ParticleRotationOrder.lean) because every
endpoint of an exact cycle is nonzero. Each motion preserves both
kernel faces and signed area.

For $F=A$ or $B$, consider the two-input table $F(x)H(y)$. Keep $x$
fixed and move $y$. Observing the full table in **either row** is
equivalent to observing the quadratic pullback, since there is an
input where both first readings give one. The first weight remains
unchanged across all three columns. The proof also supplies the
[earlier additive readings](../composition/README.md) of these weights
against the marked reference. The [simultaneous comparison](../mixing/README.md)
moves $x$ as well. These are separate questions about the same tables.

## Why the three coordinates stay together

[The span theorem](ParticleRotationSpan.lean) takes any family of
quadratics closed under linear combinations, full graph equivalence
and pullback by just $R$ and $U$. If any member has a nonzero value,
the family contains every quadratic. This strengthens the
[earlier calculation](../sectors/README.md) which tested stability
under every shared motion.

1. The [basis theorem](../mixing/ParticleMixingBasis.lean) writes
   any quadratic $D$ uniquely as $\alpha H+\beta I+\gamma J$.
2. The two samples $D$ and $D\circ U$ give
   $(D+D\circ U)/2=\alpha H$. The [extraction proof](ParticleRotationPick.lean)
   uses the recovered operations and the old two-sample calculation.
3. Pullback by $R$ rotates the coefficients to
   $(\gamma,\alpha,\beta)$. A live member has a nonzero coefficient.
   Rotate it to the first position, extract its multiple of $H$ and
   use the recovered scalar inverse. Two more rotations supply $I,J$.

The [sign calculation](ParticleRotationSigns.lean) uses all three products
$UV=W$, $VW=U$, $WU=V$ for $V=L_I$ and $W=L_J$, with the rightmost map
acting first. Reversing the order gives the opposite result by
[area symmetry](../closure/ParticleClosureSymmetry.lean). For example
$U^2 V=UW=-V$, and $V$ is onto. Thus $U^2=-1$ on points. The area
equation transfers these identities to the three signs in the table.
No exchange symmetry or preferred endpoint is used.

## Which tests are preserved?

Start from any compact kernel motion $T$. Pull all three quadratics
back through this **same** motion to $H_T,I_T,J_T$. Such pullbacks
exist on the whole plane. Write $\Delta$ for signed area, and let
$d$ denote the multiplier of $\Delta$ under $T$.

| Test on the pulled graphs | Necessary and sufficient condition on $T$ |
|---|---|
| $L_{H_T}L_{I_T}=L_{J_T}$ | $d=1$ |
| $I_T=H_T\circ R$, $J_T=I_T\circ R$, $H_T=J_T\circ R$ | $A(Tx)=uA(x)$ and $B(Tx)=vB(x)$ with $u,v$ of norm one |
| Both tests | The same two gains with $uv=1$ |

**Product.** [Transport of the area equation](ParticleRotationArea.lean)
gives $T L_{H_T}=d L_H T$. The product on the left of the test
contributes $d^2$ and the graph on the right contributes $d$.
Surjectivity lets us compare these at an input giving the unit.
The multiplier is nonzero, forcing $d=1$. Conversely area preservation
transports all three products exactly. The transformed maps preserve
both kernel faces.

**Two lifts of the same readings.** If a motion fixes the three
quadratics pointwise in value, it fixes all quadratics by the basis
theorem. The [zero lines](ParticleRotationKernel.lean) of $A^2$ and
$AB$ force two unit gains with $u^2=uv=1$. Hence it acts by a common
sign. Apply this result to the relative motion of any two candidates.
[Their three graph readings agree](ParticleRotationLift.lean) exactly
when the two motions agree everywhere or differ by one global sign.
Both signs occur and are distinct on the points. This closes the
ambiguity left in the [earlier turn calculation](../turns/README.md)
for the exact spanning triples considered here.

**Cycle.** The [cycle test](ParticleRotationCycle.lean) compares
$RT$ and $TR$ on all three graphs. Their agreement permits at most
that overall sign on points. On each reference axis, the off-axis
coordinate of its image must therefore vanish. The [positive case](ParticleRotationAxes.lean)
uses $a\ne b$. The negative case uses $a+b=1$. This leaves precisely
the two diagonal gains. Conversely such a motion commutes with $R$.

**Both.** The [area at the two reference points](ParticleRotationProduct.lean)
is multiplied by $uv$. All pairs of unit gains occur, each uniquely
up to equivalence of graphs. These motions commute. For comparison,
the [explicit witness](ParticleRotationWitness.lean) $U$ preserves all
three products while its pulled graphs fail the original cycle.

## What the datum supplies and what remains open

The public theorem starts with the [positive entry and two local return
equalities](../../polarization/RHPolarSelection.lean#L46). It obtains
the [critical pair](../../incidence-line/README.md), its nonzero gap,
the quadratic [thermal count](../../thermodynamics/ThermalProjectionCensus.lean),
the two measured thirds and an exact spanning triple from the same
solution. The endpoint may range over all $i$ with $2(3i\bar i)=1$.
Agreement of points means agreement of rows. A graph comparison tests
every input. The result is proved before membership is recorded.

The [particle manuscript](../../../papers/particles-compact-dual/tex/main.tex#L666)
motivated asking about three positions at a fixed first reading.
This calculation gives a three-dimensional space with a noncommuting
action visible in both rows. It does not select a physical color group.
In particular, keeping the original cyclic motion fixed rules out the
noncommuting example. There is a precise way to test the remaining freedom. When the
second input changes by $T$, the candidate for a transported cycle
is $T^{-1}RT$. The examples check the three graph equations for this
motion. The general Lean theorem keeps $R$ fixed. A further comparison
would have to recover the transported motion from the same primitive
readings and show which first weights and full tables remain unchanged.
It remains open which comparison describes a physical state, whether
the additive reading is electric charge and which species are forced.

## Verification

After the [upstream checks](../mixing/README.md#verification), run from
the separate copy.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/rotations/check_rotations.py
python3 -B particles/rotations/test_rotations.py
~~~

The [checker](check_rotations.py) tests the source fingerprints,
binder domains, theorem inventory and proof dependencies. Its
`--prepared` option recompiles the new proofs and replays their
dependencies from the matching local build. `--replay` also rebuilds
earlier particle modules. Both use the shared guard with one worker
and 9,536 MiB allocation and resident limits.

The [arithmetic examples](examples.py) use exact operations in a
separate test field. They supply no proof data. In the tested cases
the cycle and the three area maps generate 24 point motions with
12 distinct actions on quadratic graphs. The tests also vary the
motion, reverse orders, compare the transported cycle, remove the
fixed cycle test and check extraction on mixtures. The finite counts
are example checks. The Lean classification covers arbitrary motions
through the three equivalences above.

The new proofs import only local modules. They inherit the
[logical foundation](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md), including
quantification over predicates, elimination, equality and the use of
Lean's kernel. The field construction and host natural numbers enter
the closed example through `polar_closed`. The matching compiler and
local predecessor proof archive remain necessary for replay.

### Recorded checks

The [new replay](../../verification/particle-rotations/replay.txt)
rebuilt 14 modules against 837 matching prepared upstream modules.
All 23 new theorems reported empty axiom lists. The input binder
domains matched the three domains of `polar_select`. The independent
general replay checked 4,721 declarations including 4,017 theorems
without host natural numbers or the field model. With the closed
examples the empty kernel accepted 8,009 declarations and checked
6,494 entire theorem statements. The corrupted existence proof was
rejected. The largest resident sample was 1,290,432 KiB. One sample
returned zero after the axis proof reports. The process exited
successfully and the replay continued without a retry.

The [archive](../../verification/particle-rotations/summary.json)
passed the inventory check with 902 source fingerprints. Six arithmetic
tests and four audit tests passed, including individual removal of 111
required direct dependencies and injection of 15 unwanted dependencies.
The datum lock and seven tests, thermal inventory and 134 tests,
and mixing inventory and eleven tests passed. Four input and
critical-line files matched `4fe8bb34e`. All 3,278 files compared
with the thermal checkpoint `64f7a1f61` matched.

The [standalone thermal replay](../../verification/particle-rotations/thermal-replay.txt)
rebuilt all 682 source files, rejected the corrupted thermal proof
and matched the saved inventory byte for byte. It checked 7,858
declarations and 6,352 complete theorem statements. The highest
resident sample was 1,311,440 KiB. The monitor recorded 74 zero
samples. The guard stopped two checks, for
`ThermalRetainedModesModel.lean` and `ThermalPairBlank.lean`.
Both passed on retry. All Lean checks ran serially.
