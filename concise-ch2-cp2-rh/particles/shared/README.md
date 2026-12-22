# Which motions return all six tables?

[Public statement](ParticleSharedReturn.lean#L33) · [Frame](ParticleSharedFrame.lean#L32) · [Closed example](ParticleSharedModel.lean) · [Unordered comparison](ParticleSharedSix.lean#L36)

Apply one motion of the compact kernel to both inputs of every
table. Allow each table to land anywhere among the six. Require
agreement of the whole output at every pair of points.

The **cube of the endpoint** distinguishes cycles. A motion returning
all six tables either fixes each table or exchanges the two first
readings and reverses the cycle. The latter possibility depends on
the cube. Both cases have witnesses at every admitted unit.

## What the inputs supply

The [datum](../../polarization/RHPolarSelection.lean#L46) consists of
the positive entry and two local return equalities on a relation.
The comparison works at every admitted unit $e$, in either ordering
of the critical pair $a,b$. All readings use the same solution.
Equality of scalar names means agreement of rows.

* The linear readings $A,B$ measure against $e$ and its perpendicular
  companion $f$. The complementary motions have gains $(a,b)$ and
  $(b,a)$, with $a+b=ab=1$. Put $Z=a-b$, $m=a^2$, $n=b^2=m^2$.
  The cube roots of the unit are precisely $1,m,n$.
* Against the marked reference $A$, the [two-image comparison](../thirds/README.md)
  reads $-1/3$ on $A^2$ and $2/3$ on $AB$. The two gains sum to
  $-1$ on the square and $2$ on the mixed product. Three is the
  [thermal projection count](../../thermodynamics/ThermalProjectionCensus.lean)
  for a quadratic. The [product law](../composition/README.md)
  explains how these numbers label the variable first readings.
* Start a quadratic $H$ and take its two successive images $I,J$
  under the complementary motion. The [previous test](../mean/README.md)
  asks whether its area map preserves the kernel and the first two
  area maps compose to the third exactly. Here “exact” refers to
  that test. It gives $H=iA^2+Z^{-1}AB+\bar i B^2$ with
  $2(3i\bar i)=1$. The variable $i=H(e)$ denotes the endpoint.
  Every allowed endpoint occurs. The adjacent endpoints are $mi,ni$.

The six [distinct tables](../mean/ParticleMeanSix.lean) are

$$
\begin{array}{ccc}
 A(x)H(y)&A(x)I(y)&A(x)J(y)\\
 B(x)H(y)&B(x)I(y)&B(x)J(y).
\end{array}
$$

Here $x,y$ vary independently. To match two tables we require
$U(x)H(y)=V(Tx)C(Ty)$ for all $x,y$. The motion $T$ preserves the
compact table. All motions constructed below preserve both faces.
The [local predicates](ParticleSharedReturn.lean#L93) express the
questions. There are no new global definitions.

## What simultaneous agreement forces

First ask whether $A(x)H(y)$ can go to $A(Tx)C(Ty)$ and
$B(x)H(y)$ to $B(Tx)D(Ty)$. Allow any exact $C,D$ independently.

1. Take $p$ where $A(p)=B(p)=1$. Write $s=A(Tp)$ and $u=B(Tp)$.
   The [two slices](ParticleSharedGain.lean) give $H(y)=sC(Ty)=uD(Ty)$.
   Evaluation at $y=e$ is nonzero. Cancellation gives $A(Tx)=sA(x)$
   and $B(Tx)=uB(x)$ for every $x$.
2. The action is onto, hence $sC=uD$ everywhere. The two quadratics
   have the same nonzero mean $Z^{-1}$ before scaling. Comparing their
   [scaled means](ParticleSharedGain.lean#L71) forces $s=u$. The two
   coordinates separate points, so [the motion](ParticleSharedScalar.lean)
   is scalar.
3. The first input contributes $s$ and the quadratic contributes
   $s^2$. Thus $H=s^3 C$. The same mean comparison forces $s^3=1$.
   Both targets agree with $H$. Conversely every such scalar preserves
   all six outputs by the [coupling law](ParticleSharedDirect.lean).

Two different first readings [cannot both become the same one](ParticleSharedActions.lean).
At $e$ one is live while the other vanishes. Surjectivity on the
second input lets the comparison expose a live target there too.

For the exchanged case let $W$ exchange $A,B$. The [coefficient
calculation](ParticleSharedFlip.lean) fixes the mixed term and exchanges
the endpoints. An [exact partner](ParticleSharedMirror.lean) exists
for every exact graph. Its endpoint is $\bar i$. Removing $W$ reduces
the [exchanged comparisons](ParticleSharedExchange.lean) to the direct
case. Both targets must be the same reflected graph. The motion
remaining after exchange is a scalar with cube one. [The order
reverses](ParticleSharedOrder.lean) because $\bar m=n=m^{-1}$.

## Which cycles admit the exchange?

For nonzero $i$, write a second endpoint as $k=s i$. Then $k^3=i^3$
exactly when $s^3=1$. The [scalar proof](ParticleSharedCube.lean)
and [graph uniqueness](ParticleSharedOrbit.lean) give

$$
 k^3=i^3 \quad\Longleftrightarrow\quad
 H_k \in \{H_i,H_{mi},H_{ni}\}.
$$

Thus $W$ stays within the cycle exactly when $\bar i^{\,3}=i^3$.
In the [final equivalence](ParticleSharedReturn.lean#L167) the left
side asks only that all six tables land somewhere in the six.
There is no assumed bijection. The right side says

$$
T=s\,\mathrm{Id},\quad s^3=1
\qquad\text{or}\qquad
T=s W,\quad s^3=1,\quad \bar i^{\,3}=i^3 .
$$

Lean tests the second motion by composing $T$ after $W^{-1}$.
The [realization proof](ParticleSharedActions.lean) supplies each
motion. [Both outcomes](ParticleSharedCases.lean) of the cube test
occur. Opposite unit phases bring an admitted endpoint and its
conjugate to the same endpoint $c=\bar c$ of the same norm. A
recovered quarter turn takes $c$ to an endpoint with conjugate
ratio $-1$. This ratio has cube $-1$ and the unit differs from $-1$.

## What that says about a quark interpretation

The [earlier particle paper](../../../papers/particles-compact-dual/tex/main.tex)
suggests comparing two readings and three positions. The thirds and
the cycle are internal. Their physical interpretation remains open.

In particular, the three scalar symmetries fix every table. Consider
the motion $R$ used to generate $I(y)=H(Ry)$. Moving both inputs gives

$$
 A(Rx)H(Ry)=a A(x)I(y),\qquad B(Rx)H(Ry)=b B(x)I(y).
$$

The different gains survive exact comparison. No simultaneous motion
cycles the three positions while preserving both first labels. This
restriction concerns individual tables. Motions mixing their linear
combinations pose a separate question.

Both behaviors under exchange occur inside the same solution. The
proof leaves a family of cycles and does not identify an electric
charge measurement, a color symmetry or a unique physical spectrum.

## Verification

Run from the root of the separate copy.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/shared/check_shared.py
python3 -B particles/shared/test_shared.py
```

The [checker](check_shared.py) compares the source inventory and
audits the general and closed proofs separately. With the existing
local build prepared, use `--prepared` to recompile this package
and replay its dependencies in an empty kernel. `--replay` recompiles
the preceding local particle modules too. Use the shared guard
with one worker and allocation and resident limits of 9,536 MiB.

The [tests](test_shared.py) include exact arithmetic checks in both
orientations and controls where only one input moves or the two
first readings use different motions. They supply no data to Lean.
The dependency tests mutate the binder list and proof graph and check
for rejection. The field model for the closed example remains separate
from the general theorem. Lean's kernel and the inherited logical
foundation remain in use.

### Recorded checks

The [fresh replay](../../verification/particle-shared/replay.txt)
rebuilt 15 modules against 805 matching prepared upstream modules.
All 21 new theorems reported empty axiom lists. The three binder
domains matched `polar_select`. The independent general replay
checked 4,677 declarations including 3,973 theorems without host
natural numbers or the field model. With the closed examples, the
empty kernel accepted 7,963 declarations and checked 6,448 complete
theorem statements. It rejected a deliberately corrupted existence
proof.

The [archive](../../verification/particle-shared/summary.json) and its
869 source fingerprints passed the checker. Five exact arithmetic
tests and four audit tests passed. The audit includes removal of 77
individual proof dependencies. The upstream checks passed for the
datum lock and seven tests, the thermal inventory and 134 tests, and
the preceding mean classification and eleven tests. Four input and
critical-line files matched `4fe8bb34e`. All 3,278 files compared
with the thermal checkpoint `64f7a1f61` matched. This replay included
the thermal dependencies used here. The standalone [thermal replay](../../verification/particle-products/thermal-replay.txt)
is from a previous run.

One Lean worker ran at a time. The highest resident sample during
the fresh replay was 1,306,912 KiB. Two readings returned zero after
axiom reports. The gain check exited successfully. The guard stopped
the frame check and its retry passed, so its report occurs twice.
