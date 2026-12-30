# What can the two complementary motions read from a table?

[General theorem](ParticleProbeReturn.lean#L30) · [Assembly](ParticleProbeFrame.lean) · [Closed model](ParticleProbeModel.lean)

A fixed reference separates two families of live tables by their
responses $-1/3$ and $+2/3$. Mixed tables have no single response.
The two motions together distinguish **all** tables in the comparison,
including the mixtures and the blank table.

## Which comparison?

The [earlier particle calculation](../../../papers/particles-compact-dual/tex/main.tex#L666)
uses a chosen texture to obtain fractional values. It motivates asking
whether a comparison already present in the solution distinguishes
the two fractions even when diagonal products agree. No texture or
external charge equation enters the proof. The
[locked datum](../../polarization/RHPolarSelection.lean#L46) still
consists of a positive entry and two local return equalities on a
binary relation. The result works at every admitted unit. The
[critical pair](../factors/README.md) supplies both orders of $a,b$
with $a+b=ab=1$ and $a\ne b$. The [common frame](../covariance/README.md)
has linear readings $A,B$ at the unit $e$ and its perpendicular $f$.
On these readings the complementary motions $R,S$ act by $(a,b)$
and $(b,a)$, respectively. Their images sum to the original input.

The question concerns [couplings](../coupling/ParticleCouplingTest.lean).
Each section in the first input lies in the compact column span, vanishes
at the origin and has its square in the span. Each section in the second
input lies in the span. Every compact motion invisible to all cubics
preserves the table when applied to both inputs. These are tests on
candidate tables in the conclusion. The [existing selection](../coupling/README.md)
identifies exactly the tables
$$
 \Phi(x,y)=A(x)H(y)+B(x)J(y),\qquad H=\Phi(e,-),\quad J=\Phi(f,-)
$$
with quadratic $H,J$. These may vanish. A live table has a nonzero entry.
Equality of values means agreement of relational rows. Equality of tables
compares all inputs and all possible output representatives.

## One ratio for the whole table

For each $y$, ask for a product $C_y(x)=A(x)\Phi(x,y)$ with the same
[census gain](../thirds/ParticleThirdCensus.lean) $q$ for every $y$.
The question specifies neither $q$ nor a count. The choice to probe
the first input against the unit reading is explicit. The [product
calculation](ParticleProbeSlice.lean) and [separation](ParticleProbeSplit.lean)
give
$$
 C_y=A^2 H(y)+AB J(y),\qquad
 C_y\circ R+C_y\circ S=-A^2 H(y)+2AB J(y).
$$

The coefficients come from $a^2+b^2=-1$ and $ab+ba=2$.
For a live quadratic the [thermal count](../../thermodynamics/ThermalProjectionCensus.lean)
is three, so the last sum must equal $3qC_y$. The [zero case](ParticleProbeScale.lean)
and [coefficient comparison](ParticleProbeDecide.lean) handle blank
slices without dividing by a value of $A$ or a possibly zero section.
The count normalizes the two images alone. Including the original would
give the different gains $0,1$.

For a live coupling each row below gives equivalent conditions.

| Common gain | Vanishing row | Unique factorization | Gain of $R$ in the first input |
|---|---|---|---|
| $-1/3$ | $\Phi(f,-)=0$ | $A(x)H(y)$ | $a$ |
| $+2/3$ | $\Phi(e,-)=0$ | $B(x)J(y)$ | $b$ |

[Classification](ParticleProbeClassify.lean) tests arbitrary scalars.
[Factorization](ParticleProbePure.lean) and the [phase test](ParticleProbePhase.lean)
supply the other two descriptions. [Both families exist](ParticleProbeRead.lean)
for every live quadratic second factor. Any [exact cycle](../mixing/README.md)
$H,I,J$ therefore exhibits three independent coordinates in each family.
The theorem does not select a preferred exact cycle.

## What is lost on the diagonal?

[Two live examples](ParticleProbeCollision.lean) have the same diagonal
$A^2B$ and different ratios.
$$
 \Phi(x,y)=A(x)A(y)B(y),\qquad \Psi(x,y)=B(x)A(y)^2.
$$
At a shared input $w$ with $A(w)=B(w)=1$, their values at $(e,w)$
are $1,0$ and their values at $(f,w)$ are $0,1$. The [diagonal argument](ParticleProbeDiagonal.lean) shows why a
[common ratio and a common diagonal](ParticleProbeRead.lean) determine
a live table.

There is also a reconstruction with **no scalar test**. Compare two
couplings on each of $(Rx,x)$ and $(Sx,x)$ for every $x$. Writing
$P=AH$, $N=BJ$ for the diagonal contributions gives
$$
 D_R=aP+bN,\qquad D_S=bP+aN,\qquad D_R+D_S=P+N.
$$
[Cancellation](ParticleProbeParts.lean) uses $a\ne b$ to recover
agreement of $P$ and $N$ separately, including at their zeros.
[Reconstruction](ParticleProbeShift.lean) applies diagonal uniqueness
to the two outer products and recovers both quadratic rows. Thus the
map to the two ordered readings is injective. It does not assert that
every pair of cubics is attainable. The argument works in either
orientation and does not use the classification by fractional gains.

## Holding the reference fixed

Let $T$ preserve the compact kernel. Write $W=A\circ T$, $Z=B\circ T$
and $TU=RT$, $TV=ST$. [The axis test](ParticleProbeAxis.lean) and
[motion calculation](ParticleProbeMotion.lean) give these exact conditions
for every live quadratic $D$.

| Transported motion | $W(x)D(y)$ against the original reference | $Z(x)D(y)$ against the original reference |
|---|---|---|
| $U=R$ | $-1/3$ | $+2/3$ |
| $U=S$ | $+2/3$ | $-1/3$ |
| $U$ differs from both | No common scalar | No common scalar |

The first two cases occur for $T=R$ and for the frame exchange.
For every exact cycle the first area map $T=L_H$ gives the third
case. In the original coordinates write $H=iA^2+jAB+kB^2$.
[Its action](ParticleProbeMix.lean) has matrix
$$
 \begin{pmatrix}j&2k\\-2i&-j\end{pmatrix}.
$$
The earlier equations $j(a-b)=1$ and $2(3i\bar i)=1$ force both
entries of the first column to be live. Thus $U$ agrees with neither
original motion. Exact cycles exist. If the reference and both
motions move together with the two inputs, [transport](ParticleProbeTransport.lean)
and [restoration](ParticleProbeRestore.lean) give the original ordered
ratios in all cases.

## What remains open

The theorem classifies one measurement on the selected couplings.
It gives a possible mathematical interpretation of a pair of fractional
readings. It leaves open why the first factor should represent a particle
and why this measurement should represent electric charge. A proposed
identification needs an internal rule selecting the observable and the
allowed changes of reference. The area motion already rules out invariance
under every motion with a fixed probe. Three independent coordinates do
not establish physical color, and no species count follows here.

## Verification

Run from the root of this separate copy after the [covariance checks](../covariance/README.md#verification).

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B particles/probe/check_probe.py
python3 -B particles/probe/test_probe.py
~~~

The [checker](check_probe.py) validates the [saved inventory](../../verification/particle-probe/summary.json)
and its upstream statements. Its `--prepared` option rebuilds this
package using matching prepared upstream modules. The `--replay`
option also rebuilds the earlier particle modules. Both require the
local compiler and base proofs. Both replay the reachable declarations
in an empty kernel with one guarded worker and 9,536 MiB limits for
allocation and resident memory. [Exact examples](cases.py) test both
orientations, including 142 changes of frame per orientation. They
supply no proof terms.

The only direct Lean import from outside the package is the local
[previous entry](../covariance/ParticleCovarianceReturn.lean). The
[public proof](ParticleProbeReturn.lean) obtains the marked solution
from `polar_select`, constructs its counts and critical phases, and
uses the joint frame before recording membership. It retains the
[locked host rules](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#lean-is-the-checker)
including quantification, case analysis and elimination of existential
witnesses. The closed instance uses `polar_closed` and its inherited
natural number construction. Lean and its kernel remain trusted.

## Audit record

The [replay log](../../verification/particle-probe/replay.txt) covers 21
new modules with 865 prepared upstream modules. All 26 new theorems
reported empty axiom lists. No new global definitions were introduced.
The empty kernel checked 8,053 declarations, including 6,538 complete
theorem statements. The three public input domains matched `polar_select`.
The deliberately corrupted existence proof was rejected. The separate
general replay covered 4,763 declarations without `Nat` or the field model.
The new public theorem itself reaches 4,215 declarations, including 3,567
theorems, with no new host dependency beyond the locked selection.

The peak sampled resident memory was 1,296,288 KiB. Four module exits
returned an unavailable sample. The guard reported successful exits and
the replay completed. The [earlier standalone thermal replay](../../verification/particle-rotations/thermal-replay.txt)
remains the reference for the unchanged thermal package. The new kernel
replay checks the thermal declarations used by the particle results.
The datum lock, its seven tests, the thermal inventory and its 134 tests,
and the covariance inventory and its eight tests passed.

The [nine probe tests](test_probe.py) passed. The audit tests reject
an extra input, a new host axiom, the deletion of each of 127 required
direct dependencies, and 17 injections of results into proofs that
must be independent of them. The five exact arithmetic tests cover
zero and mixed slices, identical diagonals, reconstruction of all six
coordinates from paired readings, and simultaneous changes of reference.
All 939 source fingerprints and the bytes of the saved inventory matched.
