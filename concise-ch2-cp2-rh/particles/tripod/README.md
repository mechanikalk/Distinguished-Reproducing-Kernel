# Perpendicular triples carried by the same cycle

[Entry theorem](ParticleTripodReturn.lean) · [Closed example](ParticleTripodModel.lean) · [Frame and suppliers](ParticleTripodFrame.lean)

The [kernel comparison](../metric/README.md) gave a pair of puzzles.
The three responses to the unit probes cycle but have nonzero mutual
pairings. The three perpendicular monomial directions are preserved
individually. Can a single triple be both cyclic and perpendicular?
Can its members also have the same displacement property that selected
the mixed quadratic?

## Which comparison is being made?

The input remains the [positive entry and two local returns](../../polarization/RHPolarSelection.lean#L46).
The [earlier paper](../../../papers/particles-compact-dual/tex/main.tex)
motivated examining a threefold distinction. The tests below concern
only sections and motions already available in the solution.

Write $A,B$ for the two first readings of the common frame and $D=AB$.
The two motions $R,S$ preserving $D$ whose outputs add to the original
point are inverses. Their gains on $A,B$ are $(a,b)$ and $(b,a)$, with
$a+b=ab=1$. Put $m=a^2$, $n=b^2$, so $m+n=-1$ and $mn=1$.
If $A(x)=B(x)=1$, take $y=Rx$ and $z=Sx$. Write
$\mu(H)=(H(x)+H(y)+H(z))/3$. The [earlier cycle theorem](../cyclic/README.md)
makes this the mixed coefficient of every quadratic in this frame.

Take a nonblank quadratic $H$ and let $I(u)=H(Ru)$. Ask for all of the
following to hold on the same section.

1. Exchanging the two frame readings preserves $H$.
2. Some motion preserves $H$ and has a displacement which is itself a
   motion. This is the [same test](../factors/ParticleFactorTest.lean)
   as for $D$. The preserving motion can differ from $R$.
3. $\langle H,I\rangle=0$ in the [reproducing pairing](../metric/ParticleMetricPair.lean).

[CyclicAxis](ParticleTripodTest.lean) records these comparisons with a
representative of mean one. This normalization loses no nonblank
solution, as proved below. It fixes how we report a section on a line.
The starting datum supplies the motions and the measurements. It does
not require all quadratics to pass these particular tests.

## Why the unit mean is available

Write $J=I\circ R$. Three measurements determine the whole graph, so
[rotation and addition](ParticleTripodSum.lean) yield

$$
J\circ R=H,\qquad H+I+J=3\mu(H)D.
$$

The pairing is invariant under simultaneous motion. One zero pairing
and conjugacy supply all six. If the mean were zero, pairing the sum
against $H$ would give zero squared length. Definiteness then forces
$H$ to vanish everywhere. Thus the mean is
[nonzero](ParticleTripodLive.lean). The [unique multiplier](ParticleTripodNormalize.lean)
giving mean one is its inverse. Scaling all members together preserves
the three tests.

## Solving the simultaneous equations

The frame exchange and the unit mean determine the form

$$
H_c=AB+c(A^2+B^2).
$$

This follows by [reading both endpoints](ParticleTripodExchange.lean)
of a general quadratic. Conversely these coefficients give exchange
symmetry on the entire plane.

**The displacement test fixes the conjugation law.** Take the existing
perpendicular reversal sending the unit to its companion, written in
coordinates as $(A,B)\mapsto(-B^*,A^*)$. A live centered section admits
a complementary motion exactly when it preserves its line under partner
reversal, by [the factor proof](../factors/ParticleFactorAgreement.lean).
Its proportionality factor is initially unknown.

At the [quarter-turn probe](ParticleTripodProbe.lean) $(1,i)$ the two
squares cancel. The reversed point is $(i,1)$. Both values of $H_c$ are
$i$ and $i^*=-i$, so the [factor is forced to be minus one](ParticleTripodSplit.lean).
Now compare the endpoints. [Reversing the section](ParticleTripodPartner.lean)
gives its negative exactly when $c^*=-c$. This proof works for every
reversal pinned to the frame.

**The perpendicularity test fixes the norm.** The two endpoint columns
are $J_e=3A^2$ and $J_f=3B^2$. [Expand](ParticleTripodExpand.lean)
$3H_c=c(J_e+J_f)+3D$. The [preceding section](ParticleTripodNeighbor.lean)
has endpoint values $mc,nc$, summing to $-c$. Pairing with it gives

$$
3\langle H_c,I\rangle
=c\,\overline{(mc+nc)}+3\langle D,I\rangle
=-cc^*+\frac12 .
$$

The [mixed term](ParticleTripodMiddle.lean) uses the previously proved
$6\langle H,D\rangle=\mu(H)$. Thus [perpendicularity](ParticleTripodOrthogonal.lean)
is equivalent to $2cc^*=1$.

Taken together these give $2c^2=-1$. [Both roots exist](ParticleTripodPhase.lean)
in the recovered scalar arithmetic. They are the two quarter turns times
the inverse of a self-adjoint square root of two. Both are nonzero.
[Selection](ParticleTripodSelect.lean) proves both directions and
[realization](ParticleTripodClassify.lean) proves there are exactly two
normalized starting graphs up to pointwise equivalence. The scalar
construction uses neither the kernel pairing nor a candidate section.

## What the two signs mean

The [transverse half-turn](ParticleTripodReflect.lean) $(A,B)\mapsto(A,-B)$
is a shared motion fixing the marked unit. It exchanges the two
solutions up to a common sign. Each [orbit](ParticleTripodOrbit.lean)
has three [independent members](ParticleTripodIndependent.lean).
Their mutual pairings are zero, their squared lengths are all
[one half](ParticleTripodLength.lean), and their sum is $3AB$.
The other two members inherit their own complementary motions by
[transport](ParticleTripodCarry.lean). With the alternative convention
that the sum is $AB$, all sections are divided by three and all squared
lengths by nine.

The result holds for every admitted unit, both orders of the critical
phases, and every frame exchange supplied in the theorem. The
[earlier two-input result](../coupling/README.md) realizes each quadratic
section against both first weights. The readings $-1/3,2/3$ concern the
first factor under the [unit-probe rule](../composition/README.md).
The sign of $c$ is a separate distinction.

The first open implication is whether an intrinsic observation of
particle states requires these tests, especially frame exchange and
perpendicularity. A proof would need to start from such an observation
and derive the tests, or show that the same equations follow by another
route. Other triples can pass fewer tests. For example replacing the
two equal coefficients by $c\lambda,c\lambda^*$ with a suitable
nonreal unit phase can keep the partner and perpendicularity comparisons
while losing exchange symmetry. The [exact examples](test_tripod.py)
include this case. Independent motion of the second argument also
retains the [diagonal obstruction](../cyclic/README.md). Physical
electric charge, color symmetry, spin, masses and a particle spectrum
remain unproved.

## Further comparison suggested by exact examples

The [signed area](../alternating/README.md) lets us compare the two
orders of applying a pair of transformations. For each quadratic $H$,
ask whether a map $L_H$ is determined by

$
\Delta(L_H x,y)=H(x+y)-H(x)-H(y).
$

For the coordinate polynomial $H=uA^2+vAB+wB^2$, testing against the two
frame directions gives the matrix

$
L_H=\begin{pmatrix}v&2w\\-2u&-v\end{pmatrix}.
$

The [arithmetic test](test_tripod.py) checks the area identity, adjoint
and both product orders on exact examples. For the normalized family it
finds $L_H L_I+L_I L_H=2(1+2c^2)\,\mathrm{Id}$. At the selected roots the
two orders cancel and each map squares to $3\,\mathrm{Id}$. This raises a
further question about whether the complementary motions already encode
this cancellation. The matrix calculation is exploratory. The Lean
theorems above do not use these matrices or prove this correspondence.

## Verification

Run in the separate copy after the [metric checks](../metric/README.md#verification).

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/tripod/check_tripod.py
python3 -B particles/tripod/test_tripod.py
~~~

The [checker](check_tripod.py) checks the upstream source hashes and
proof inventories, argument domains, the actual dependency graph and
exclusions between the tests and their solutions. Its `--prepared`
option rebuilds this package and replays its transitive proof closures
using matching local proof data. `--replay` rebuilds the particle
suppliers too. The [tests](test_tripod.py) use exact arithmetic examples
and deliberate corruptions of the inventory. They supply no proof data.

The only upstream Lean import is the [metric entry](../metric/ParticleMetricReturn.lean).
The general proof retains Lean's type theory, predicate quantification and
kernel. The closed example inherits host natural numbers and the existing
field construction through `polar_closed`. These remain dependencies
under the [contributor standard](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

The [recorded replay](../../verification/particle-tripod/replay.txt)
rebuilt 26 new modules against 682 matching prepared modules. All 33
theorems and the comparison definition reported empty axiom lists.
The general proof replay without host natural numbers or the field model
checked 4,514 declarations and 3,811 theorems. The combined replay
including the closed examples checked 7,794 declarations and 6,280
complete theorem statements. The three binder domains matched
`polar_select`. The corrupted existence proof was rejected.
The [inventory](../../verification/particle-tripod/summary.json), its
751 source and inventory fingerprints, and 12 tests passed. One worker
ran under the 9,536 MiB allocation and resident limits. The highest
observed resident sample was 1,155,056 KiB. Five samples were unavailable.

Upstream checks covered the input lock and seven tests, the saved
thermodynamics inventory and 134 tests, and the metric inventory and 11
tests. The 3,278 tracked files at the thermodynamics checkpoint
`64f7a1f61` and the four input and critical-line sources at
`4fe8bb34e` matched byte for byte. The
[standalone thermal replay](../../verification/particle-products/thermal-replay.txt)
is an earlier record. This run freshly replayed the proof closures used
by the particle results.
