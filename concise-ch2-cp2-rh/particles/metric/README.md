# What the compact kernel measures on the three responses

[General theorem](ParticleMetricReturn.lean) · [Closed example](ParticleMetricModel.lean) · [Shared frame](ParticleMetricFrame.lean)

The [cyclic calculation](../cyclic/README.md) gives three independent quadratic
responses $U,V,W$ at each of two first weights. The same motion cycles them.
Independence alone leaves their relative angles open. Which comparisons
does the compact kernel give?

The input remains the [positive entry and two local return equalities](../../polarization/RHPolarSelection.lean#L46).
The general theorem works for every admitted unit and either order of
the critical phases. Equality of scalars means agreement of rows. Equality
of sections means equivalence of their whole graphs.

## Reading the kernel

Write $P(x,y)$ for the recovered point pairing. Along a ray in the
first variable the compact kernel has the form $(1+uP(x,y))^3$.
[Extracting the quadratic coefficient](ParticleMetricColumn.lean)
gives a unique section $J_y(x)=3P(x,y)^2$. Exchanging $x,y$ conjugates
its value.

[ColumnPair](ParticleMetricPair.lean) records all consequences of
reading $J_y$ against a second section $H$ as $\overline{H(y)}$,
using linear combinations in the first argument and transport through
equivalent graphs and rows. This is a definition of the comparison
under investigation. It leaves open existence for every pair,
consistency between different expansions, and positivity.

* [Reproduction](ParticleMetricReproduce.lean) gives
  $\langle H,J_y\rangle=H(y)$ whenever a pairing exists.
* [Conjugacy](ParticleMetricHermitian.lean) and [motion
  invariance](ParticleMetricMotion.lean) follow from the columns.
  Simultaneously moving both sections preserves their pairing.
* [Existence](ParticleMetricFull.lean) uses three columns, the
  complementary motion and the earlier inverse measurement. With this
  result [the extension is unique](ParticleMetricLaws.lean) among
  single-valued, row-compatible linear readings with those column values.
  The comparison separates all sections.

These results select the reproducing pairing for this quadratic
component. Other questions about the kernel can define other observables.

## Two triples in the same quadratic space

Let $A,B$ be the readings against the unit $e$ and its companion $f$.
Put $D=AB$. Take $x$ with $A(x)=B(x)=1$, $y=Rx$ and $z=Sx$ for the
two complementary motions. They preserve $D$, and $y+z=x$.
The [point comparisons](ParticleMetricPoints.lean) and the quadratic
columns give the two matrices in that order

$$
[P(u,v)] =
\begin{pmatrix}2&1&1\\1&2&-1\\1&-1&2\end{pmatrix},
\qquad
[J_v(u)] =
\begin{pmatrix}12&3&3\\3&12&3\\3&3&12\end{pmatrix}.
$$

The probe values of $U,V,W$ are the three coordinate vectors.
For example [the first response](ParticleMetricLift.lean) satisfies
$54 U=6J_x-(J_x+J_y+J_z)$. Each side has the same three readings.
The earlier result that three readings recover every quadratic then
gives equality everywhere. The other two responses follow by transport.

Inverting the column comparison this way gives the
[response pairings](ParticleMetricTable.lean)

$$
[\langle U_i,U_j\rangle] =
\frac{1}{54}\begin{pmatrix}5&-1&-1\\-1&5&-1\\-1&-1&5\end{pmatrix}.
$$

Thus the three cyclic responses are independent and overlap. Using
an ordinary dot product of the three sampled values would lose the
kernel's reproduction law. The factors $6$, $18$, $54$ and $5$ are
[derived in the recovered arithmetic](ParticleMetricNumbers.lean).
The common component satisfies $U+V+W=D$. Summing the three columns
yields $18D$, so [the invariant mean](ParticleMetricReading.lean)
has an independent description

$$
6\langle H,D\rangle
=\frac{H(x)+H(y)+H(z)}{3}.
$$

The [frame columns and mixed section](ParticleMetricWeights.lean)
give a second triple. In the same order as the monomials
$A^2,AB,B^2$ they are $J_e=3A^2,D,J_f=3B^2$. They are pairwise
perpendicular, with squared lengths $3,1/6,3$. The motion cycling
the first triple acts on these three lines by $a^2,1,b^2$, where
$a+b=ab=1$. The distinction between permuting a triple and preserving
its three lines matters for interpreting the recovered states.

## Positive length

For a quadratic $H$, put $u=\langle H,U\rangle$, $v=\langle H,V\rangle$,
$w=\langle H,W\rangle$ and $q=u+v+w$. The [column relations](ParticleMetricAxis.lean)
give $H(x)=9u+3q$ and its translates. Expanding $H$ using its three
values and applying conjugacy yields

$$
\langle H,H\rangle
=9(|u|^2+|v|^2+|w|^2)+3|q|^2.
$$

The [sum of squares](ParticleMetricPositive.lean) uses the recovered
real order. [Definiteness](ParticleMetricDefinite.lean) says the result
is a real square and vanishes exactly when $H$ vanishes everywhere.

## Interpretation

The first weights of the [two-input tables](../coupling/README.md)
have readings $-1/3$ and $2/3$ under the [unit-probe product rule](../composition/README.md).
The quadratic factor now has a positive pairing shared by both families.
No particle labels or rule identifying electric charge enter these proofs.
A three-dimensional space has many bases. This calculation distinguishes
two bases selected by specific tests. It does not exhaust triples with
other tests, identify a physical color symmetry or select a spectrum of
quarks. Independent transport of the second argument still has the
[diagonal obstruction](../cyclic/README.md).

## Verification

Run from the separate copy after the [cyclic checks](../cyclic/README.md#verification).

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/metric/check_metric.py
python3 -B particles/metric/test_metric.py
~~~

The [checker](check_metric.py) checks hashes, prior statements, the
three binder domains, the dependency paths through the critical line
and thermodynamics, and exclusions protecting the comparison definitions
from the conclusions. The [tests](test_metric.py) exercise exact examples
and corruptions of the proof inventory. Use the checker's `--prepared`
for a guarded rebuild against matching local proof data and empty-kernel
replay. `--replay` rebuilds upstream particle modules too.

The only external module of this package is the local
[cyclic entry](../cyclic/ParticleCyclicReturn.lean). General proofs
retain Lean's type theory and predicate quantification. The closed
example inherits the existing field construction and host natural
numbers through `polar_closed`. Eliminating those dependencies remains
a [longer-term goal](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

The [recorded replay](../../verification/particle-metric/replay.txt)
rebuilt 24 modules against 658 prepared upstream modules. All 43
theorems and two definitions reported empty axiom lists. The general
replay without host natural numbers or the field model checked 4,481
declarations and 3,779 theorems. Including the closed examples the
kernel replayed 7,760 declarations and checked 6,247 complete theorem
statements. The three input domains matched `polar_select`, and the
deliberately corrupted existence proof was rejected. The
[archive](../../verification/particle-metric/summary.json) and 11 tests
passed. The single worker ran under the 9,536 MiB allocation and
resident limit. The highest observed resident sample was 1,178,192 KiB.
Two samples were unavailable and the guard retried one module.

The original lock and seven tests, the saved thermal inventory and 134
tests, and the cyclic inventory and 11 tests passed. The 3,278 files
at thermal checkpoint `64f7a1f61` and the four input and critical-line
sources at `4fe8bb34e` matched byte for byte. The
[standalone thermal replay](../../verification/particle-products/thermal-replay.txt)
is an earlier record. This run independently replayed the transitive
proof dependencies of the particle results.
