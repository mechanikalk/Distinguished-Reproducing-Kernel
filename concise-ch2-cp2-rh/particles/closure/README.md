# When does a product return to the quadratic readings?

[Public theorem](ParticleClosureReturn.lean#L31) · [Closed model](ParticleClosureModel.lean#L31) · [Same frame throughout](ParticleClosureFrame.lean#L31)

The [previous comparison](../area/README.md) constructed a map $L_H$
for every quadratic $H$. Take one such reading and its next two
neighbors under the recovered cycle. **Can composing two of the maps
give the map of any quadratic at all?** This question supplies neither
the answer nor a multiplier.

Among the exchange-symmetric starting readings of mean one, closure
selects precisely the two previously recovered starting graphs.
In either orbit, each ordered pair in cyclic order produces a multiple
of the third. The multiplier is the phase difference already measured
in the internal critical-line argument. There is exactly one nonzero
common rescaling for which every cyclic pair reproduces the third
map exactly. At this scale, applying a map twice reverses every input.
Applying it four times returns the original row.

## The scope of the comparison

The input is [one positive entry and two return equalities](../../polarization/RHPolarSelection.lean#L46).
The theorem holds at every admitted unit and for either order of the
critical phases. Equality of points means agreement of all comparisons.
Equality of section graphs means pointwise equivalence. The only new
Lean declarations in the proof are theorems.

Let $A,B$ be the two linear readings in the frame of the unit and its
perpendicular companion. The complementary motions $R,S$ have gains
$(a,b)$ and $(b,a)$ with $a+b=ab=1$. They satisfy $R+S=1$ and
$RS=SR=1$. Put $h=a-b$. The [phase gap](../factors/ParticleFactorGap.lean)
has squared norm three. The [line comparison](ParticleClosureGap.lean)
makes its conjugate its opposite, so $h^2=-3$.

Write $I(x)=H(Rx)$ and $J(x)=I(Rx)$. The [cycle](../tripod/ParticleTripodSum.lean)
closes with $H(x)=J(Rx)$. These neighbors exist for every quadratic of
unit mean. The new test is applied to every such cycle with $H$ fixed
by frame exchange. In this class the mixed coefficient is one and the
two pure coefficients coincide. Thus $H=AB+c(A^2+B^2)$ with $c$ still
free. The [earlier normalization](../tripod/ParticleTripodNormalize.lean)
justifies this mean for nonblank solutions of the previous tests.

## Necessity without a proposed product

Signed area determines the map by
$$
\Delta(L_H x,y)=H(x+y)-H(x)-H(y).
$$
Set $U=L_H$, $V=L_I$, $W=L_J$, with the rightmost factor applied
first. Suppose $UV=L_D$ for some quadratic $D$. Symmetry of the
right side in $x,y$ gives
$$
\Delta(UVx,y)=\Delta(UVy,x)=-\Delta(VUx,y).
$$
The two independent area probes therefore give $UV+VU=0$ everywhere.
This [argument](ParticleClosureSymmetry.lean#L55) works for arbitrary
quadratics. It uses no cyclic orbit, prescribed angle, or target
for the product.

In the frame above, even cancellation at the unit implies the
[earlier joint test](../area/ParticleAreaSelect.lean) for perpendicularity
and complementary displacement. This forces $2c^2=-1$.
[Both roots occur](../tripod/ParticleTripodClassify.lean), the two
graphs are distinct, and the transverse half-turn exchanges them
up to an overall sign. Existence of a product for both roots still
requires the converse proof.

## Which product is forced?

The two gains multiply to the unit, so the motion preserves signed
area. [Transporting the area equation](ParticleClosureMove.lean) gives
$UR=RV$, $VR=RW$, $WR=RU$. The [frame calculation](ParticleClosureShift.lean)
then uses the mixed coefficient one to give
$$
RU=US+h\,\mathrm{Id}.
$$
The two off-diagonal terms agree because the two gains exchange places.
The difference on the diagonal is $h$. This identity holds before
asking for a product.

The [third iterate](../factors/ParticleFactorPeriod.lean) reverses
points, so $R^2=-S$ and $S^2=-R$. Apply the preceding identity to $Sx$.
Here $RUS=W$ and $US^2=S^2V=-RV$, giving
$$
W+RV=hS.
$$
Apply it next to $RVx$. At a selected seed $U^2=3\,\mathrm{Id}$,
so $RURV=RU^2R=3R^2$. Hence
$$
UV+hRV=3R^2=h^2S=hW+hRV.
$$
Cancellation [identifies the product](ParticleClosureProduct.lean#L35).
[Transport around the cycle](ParticleClosureOrbit.lean#L36) yields
$$
UV=hW,\qquad VW=hU,\qquad WU=hV.
$$
The reverse orders give the opposite outputs. These equations apply
on the whole plane. They use the same $h$ as the critical comparison
in the public theorem.

The equation determines the section, too. At the repeated input the
area recovers [twice its value](ParticleClosureRecover.lean#L32).
Consequently any quadratic representing $UV$ agrees everywhere with
$hJ$. Its [measured mean](ParticleClosureTable.lean#L34) is $h$, so
the multiplier can be read back from the product alone.

## The scale for exact reproduction

A common multiplier $d$ on the sections acts [twice on the product](ParticleClosureScalar.lean#L57).
Thus $(dU)(dV)=dW$ requires $d^2hW=dW$. The zero multiplier is
vacuous. For a live multiplier, evaluate at $We$. The next output
$W^2e=3e$ is a nonzero scalar, so both cancellations are justified.
The [exact criterion](ParticleClosureExact.lean#L35) is $dh=1$.
Each cyclic pair forces the same unique row.

Write $P=dU$, $Q=dV$, $T=dW$. With this common scale the maps satisfy
$$
PQ=T,\qquad QT=P,\qquad TP=Q,\qquad
P^2=Q^2=T^2=-\mathrm{Id}.
$$
These are relations between the maps on the original two-coordinate
plane. The [four-step proof](ParticleClosureNormalize.lean#L32) checks the
second and fourth iterates, including the zero row. Two steps return
the starting row exactly when that row is zero. The four-step behavior
is obtained from composition and the phase measurement. No period is
imposed on these maps in the comparison.

## What remains open

The [prior paper](../../../papers/particles-compact-dual/tex/main.tex)
motivated asking how the frame acts on the three directions. The
[separation result](../area/ParticleAreaFrame.lean#L33) still supplies
two distinct first readings at each of the three directions for either
starting sign. The [return fractions](../thirds/README.md) concern the
first factor. The sign of $c$ and the ordering of the phases are
separate distinctions.

The classification is relative to the indicated observations.
Closure answers the earlier perpendicularity question inside the
normalized exchange-symmetric class. The first missing implication is
why the observation of a particle should require that class and closure.
The [exact examples](test_closure.py) show that unequal endpoint
coefficients can admit closure even for a nonperpendicular triple.
Changing the mean changes the product multiplier. No result here
identifies physical charge, color, spin, or a complete particle list.
One further internal test is whether the normalized maps preserve the
two original tables and how acting by them changes the three readings.

## Dependencies and checks

The only upstream proof import is [ParticleAreaReturn](../area/ParticleAreaReturn.lean).
The proof retains Lean's type theory, quantification over predicates,
elaborator and kernel. The [closed realization](ParticleClosureModel.lean)
uses the existing field construction through `polar_closed` and inherits
host natural numbers. The [contributor guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md)
tracks the longer goal of removing these dependencies.

Run in this separate copy after the [area checks](../area/README.md#verification).

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/closure/check_closure.py
python3 -B particles/closure/test_closure.py
~~~

The [checker](check_closure.py) with `--prepared` rebuilds the new proof
modules against matching supplier files and replays the transitive
proofs in a fresh kernel. The `--replay` option also rebuilds the particle
suppliers. Both need the prepared compiler and base archive. The
[test calculations](test_closure.py) use exact arithmetic and supply
no proof data.

The [recorded run](../../verification/particle-closure/replay.txt)
rebuilt 16 modules using 724 matching prepared modules. All 23 new
theorems reported empty axiom lists. The general entries replayed
4,556 declarations and 3,852 theorems without host natural numbers or
the field model. Including the closed examples the empty kernel
checked 7,838 declarations and 6,323 complete theorem statements. The
three input domains matched `polar_select`, and the corrupted existence
proof was rejected. One worker ran under the 9,536 MiB allocation and
resident limits. The peak RSS sample in this replay was 1,179,952 KiB.

The [archive](../../verification/particle-closure/summary.json) and
785 fingerprints passed the checks, as did six exact examples and four
audit tests. The dependency checks keep the argument from symmetry
independent of the orbit calculation and check the suppliers for the
critical gap, return scale and period. The upstream runs covered the
datum lock and seven tests, the thermodynamics inventory and 134 tests,
and the area inventory and 11 tests. All 3,278 tracked files at the
thermal checkpoint `64f7a1f61` and the four compared input and
critical-line sources at `4fe8bb34e` matched byte for byte.
The [standalone thermal replay](../../verification/particle-products/thermal-replay.txt)
is an earlier record. This run freshly replayed the dependencies
used by the particle results.
