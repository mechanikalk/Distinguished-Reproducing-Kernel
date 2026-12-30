# What do the two readings lost on the diagonal measure?

The [entry theorem](ParticleAlternatingReturn.lean) starts from the
[one positive entry and two returns](../../polarization/RHPolarSelection.lean#L46).
At each admitted unit it recovers both faces, the frame, complementary
critical phases and the comparisons below. The [closed example](ParticleAlternatingModel.lean)
has no premises. Equality of values means equality of rows. Equality of
readings means equivalence of their full graphs.

## The two hidden coordinates

Write $A(x)$ for the linear reading against the unit $e$ and $B(x)$
for the one against its perpendicular companion $f$. The
[preceding two-input proof](../coupling/README.md) characterizes all
tables passing the [coupling test](../coupling/ParticleCouplingTest.lean).
They are linear in the first input and quadratic in the second, with
six independent coefficients. Only four combinations are visible in
$P(x,x)$. Which tables are completely invisible there?

The [factorization](ParticleAlternatingFactor.lean) and its
[converse](ParticleAlternatingLift.lean) give the exact answer.

$$
P(x,x)=0\quad\text{for all }x
\quad\Longleftrightarrow\quad
P(x,y)=\underbrace{[A(x)B(y)-B(x)A(y)]}_{\Delta(x,y)}Z(y)
\quad\text{for a unique linear } Z.
$$

Here $P$ ranges over the accepted tables. The area $\Delta$ is the
existing signed area relation `wa`. The proof obtains the two rows
$B Z$ and $-A Z$ from the previous diagonal calculation. It then
recovers the entire table by linearity in the first input. Conversely,
each linear $Z$ gives a unique table that passes the original test.
At any nonzero $y$ there is an $x$ with nonzero area, so the product
recovers $Z(y)$. At the origin linearity supplies zero.

In frame coordinates $Z(e)=-P(f,e)$ and $Z(f)=P(e,f)$. Thus an
observer who sees only coincident inputs misses two independent
measurements. Exchanging the inputs reverses the area and replaces
$Z(y)$ by $Z(x)$. The [exchange theorem](ParticleAlternatingSwap.lean)
shows that a fixed multiplier for exchanging the **whole** table forces
every value to vanish. This holds for all accepted tables.

## How the two readings transform

A table motion $T$ has a [unique unit determinant](ParticleAlternatingArea.lean)
$d$ measured by $\Delta(Te,Tf)$. The recovered action on a pair is

$$
\Delta(Tx,Ty)=d\,\Delta(x,y).
$$

Consequently the [gain test](ParticleAlternatingGain.lean) works both ways.
For a scalar $h$, the identity $Z(Ty)=h Z(y)$ at every point is
equivalent to $P(Tx,Ty)=dh P(x,y)$ at every pair. Two motions are
especially informative.

* Multiplying both points by the same unit $s$ multiplies the area by
  $s^2$ and the reading by $s^3$. The [order proof](ParticleAlternatingOrder.lean)
  establishes order three for every accepted table directly from its
  two slices. For a live table this is the unique admitted order.
* Fixing $e$ and multiplying the perpendicular axis by $s$ multiplies
  the area by $s$. The joint weight is therefore one higher than the
  weight of $Z$. Both directions are proved for every recovered step.

There is a reverse check on the first comparison.
[Preserve just the two tables](ParticleAlternatingCenter.lean)
$\Delta A$ and $\Delta B$ pointwise. Both primitive readings must
then have the same gain $a=d^{-1}$. Together they determine every
point, so $T=aI$. Measuring its area again gives $d=a^2$, hence
$a^3=1$. This implication never invokes the coupling test or assumes
the motion fixes the cubics. Conversely the three common scalar
motions fixing the cubics fix both tables. The two tables therefore
recover exactly the same stabilizer as all the visible cubic sections.

## Which lines and readings occur?

Here live means having at least one nonzero value. Among live tables
with blank diagonal, [one perpendicular quarter turn](ParticleAlternatingDetect.lean)
detects exactly those with a scalar response under every shared motion
fixing $e$. The [two lines](ParticleAlternatingPair.lean) are both
realized. Each is [unique up to a single multiplier](ParticleAlternatingRatio.lean)
on the entire table. The [mixed example](ParticleAlternatingMix.lean)
with $Z(e)=Z(f)=1$ is live and has no scalar gain for that turn.
Thus the two lines exhaust the weight lines. They do not exhaust the
possible tables.

The [earlier product comparison](../composition/ParticleCompositionSelect.lean)
fixes the additive rule on attained positions once the two readings
against the unit probe agree with the quadratic census. In conventional
notation it is $q(j,i)=i-j/3$ for total order $j$ and perpendicular
weight $i$. The [reading proof](ParticleAlternatingRead.lean) checks
the same calibration on all four positions.

| Reading | Order | Weight | Value |
| --- | ---: | ---: | ---: |
| $A$ | 1 | 0 | $-1/3$ |
| $B$ | 1 | 1 | $2/3$ |
| $\Delta(x,y)A(y)$ | 3 | 1 | $0$ |
| $\Delta(x,y)B(y)$ | 3 | 2 | $1$ |

The two changes combine to give $1-2/3=1/3$. The entry theorem
supplies the same third $d_0$ with $3d_0=1$, $d_0+q(1,0)=0$ and
$d_0+q(1,1)=1$. No sign was chosen to match a desired particle list.

## What remains open

The primitive pair is a candidate for the down-type and up-type charge
pattern. The three scalar symmetries are three transformations, and
their action on each primitive line is by a phase. This calculation
does not supply three independent color states. The physical meaning
of the unit probe, the selection of a charge observable, the particle
and antiparticle assignment, spin and binding still need justification.
The choice of the two-input question and the use of the same position
reading are explicit. No physical premise was added to the datum.

## Verification

From the separate copy, after preparing the [coupling proofs](../coupling/README.md#verification),
run the following checks.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/alternating/check_alternating.py
python3 -B particles/alternating/test_alternating.py
~~~

The [checker](check_alternating.py) verifies the proof inventory,
upstream hashes, binder domains, direct dependencies and exclusions.
It requires the three definitions to be independent of the proposed
classification. In particular the recovery of the cubic constraint
cannot use the coupling condition. The [tests](test_alternating.py)
include exact arithmetic examples and proof graph mutations. Use
`--prepared` on the checker for a guarded rebuild with matching
upstream proof data and two empty-kernel replays, or `--replay` to
rebuild upstream particle modules too.

This directory imports only its own modules and the local
[coupling entry](../coupling/ParticleCouplingReturn.lean). General
proofs retain Lean's logic, types and quantification over predicates.
The example inherits the field construction and host natural numbers
through `polar_closed`. The kernel and its logic remain dependencies.
See the [development guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

The [independent replay](../../verification/particle-alternating/replay.txt)
rebuilt 16 modules against 622 prepared upstream modules. All 29 new
theorems and three definitions reported empty axiom lists. The general
replay without host natural numbers or the field model checked 4,403
declarations and 3,705 theorems. The combined replay including closed
examples checked 7,680 declarations and 6,171 complete theorem statements.
The three binder domains matched `polar_select` and the deliberately
corrupted existence proof was rejected. The [archive](../../verification/particle-alternating/summary.json)
and all 13 tests passed. A single worker ran under the 9,536 MiB guard.
Peak observed resident memory was 1,156,896 KiB. Two samples were
unavailable and the guard retried one module.

Upstream checks included the original lock and seven tests, the saved
thermodynamics inventory and 134 tests, and the coupling inventory
and ten tests. The 3,278 tracked files at thermodynamics checkpoint
`64f7a1f61` and the four input and critical-line sources at
`4fe8bb34e` matched byte for byte. The [standalone thermodynamics replay](../../verification/particle-products/thermal-replay.txt)
is an earlier record. This run replayed the transitive proof closures
needed here and checked the saved standalone inventory.
