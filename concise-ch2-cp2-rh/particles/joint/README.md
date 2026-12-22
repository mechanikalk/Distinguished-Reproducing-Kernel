# What does a complementary pair determine?

Start with the [one positive entry and two local equalities](../../polarization/RHPolarSelection.lean#L46).
The [public theorem](ParticleJointReturn.lean#L35) recovers a unit and works at
every admitted unit. The [closed example](ParticleJointModel.lean#L30)
realizes the conclusion. No motion, reference direction or particle label
is an input to either construction.

A **complementary pair** consists of two motions of the compact table for
which $Rx+Sx=x$ at every point. The [previous result](../traces/README.md)
gives $S=R^{-1}$ and classifies the gains of the sum of their readings.
Here we keep the scaling order of the very same section $F$.
[JointMode](ParticleJointRead.lean#L32) asks two questions at once.

$$
F(sx)=s^j F(x), \qquad F(Rx)+F(Sx)=pF(x).
$$

The first equation abbreviates the previously recovered order test.
The symbols stand for operations on the recovered rows.
A label $(j,p)$ occurs if some section satisfying both tests takes a
nonzero value. A section may have several components and fail to have
a single label.

## The distinction between four and six

The [case theorem](ParticleJointCases.lean) covers **every** complementary
pair. If a motion multiplies the whole plane by a single scalar, the two
motions are the scalar phases $a,b$ with $a+b=ab=1$. Exactly four labels
occur. Every other pair fixes a nonconstant section and realizes all six
labels. Both cases [exist at every unit](ParticleJointReturn.lean#L95).

| Scaling order $j$ | Gain $p$ | Scalar pair | Other pair | Example for the other pair | Thermal counts |
|---:|---:|:---:|:---:|:---:|:---:|
| 0 | 2 | yes | yes | $1$ | $1,1$ |
| 1 | 1 | yes | yes | $A$ | $2,4$ |
| 2 | 2 |  | yes | $AB$ | $3,9$ |
| 2 | −1 | yes | yes | $A^2$ | $3,9$ |
| 3 | −2 | yes | yes | $A^3$ | $4,16$ |
| 3 | 1 |  | yes | $A^2B$ | $4,16$ |

The examples use two first-order readings $A,B$ that together reproduce
the pairing. One motion acts with gains $a,b$ on them, the other with
$b,a$. For example $AB$ is fixed because $ab=1$. The gain of $A^2$ is
$a^2+b^2=(a+b)^2-2ab=-1$.

There is also a **reverse determination**. The family of fixed quadratics
alone determines the [unordered pair of motions](ParticleJointRecover.lean)
and hence all the joint tests. If there is a nonzero fixed quadratic, it
[spans this entire family](ParticleJointLine.lean), and the multiplier of
each member is unique up to row equality. If there is none, the pair has
to be the unique unordered scalar pair. This recovers a pair from its fixed
subspace. The datum still admits both cases.

## Proof path

1. [Keep the scaling order](ParticleJointPower.lean) while splitting a
   section by its two-motion response. Evaluate the split at $x$ and $sx$
   and use uniqueness for the two different gains. [Constants and linear
   readings](ParticleJointLow.lean) already have a single gain each.
   [Existence](ParticleJointSplit.lean) and [uniqueness](ParticleJointUnique.lean#L76)
   of the six components follow by combining the scaling and response
   decompositions. Some components can vanish. The [exclusion proof](ParticleJointOnly.lean)
   works before any examples are supplied.
2. [Gain $2$ means preservation and gain $-2$ means a sign change](ParticleJointPeak.lean).
   This implication uses the relations of the motions. An equality for
   the sum of two arbitrary values would not suffice.
3. [Test a linear reading](ParticleJointEigen.lean) by forming
   $F(Rx)-bF(x)$. A nonzero difference has gain $a$ under $R$. A zero
   difference says that $F$ already has gain $b$. Apply both tests to
   readings determining the whole table. [Either the motion is scalar
   or both phases occur](ParticleJointBranch.lean). In the latter case
   the [product of two live readings](ParticleJointProduct.lean) is
   nonzero somewhere, vanishes at the origin and is fixed. This constructs
   the quadratic that the earlier preservation question took as its subject.
4. [Construct a reference pair](ParticleJointReference.lean) and [transport
   the examples](ParticleJointAlign.lean#L46) to the fixed quadratic just
   found. The six representatives take the unit value at one common input.
   Their orders and perpendicular zeros [separate the representatives
   and exhaust the resolved ray classes](ParticleJointCover.lean).
   [Exchange](ParticleJointPair.lean) leaves the tests unchanged.
5. [The internal critical-line test](ParticleJointCritical.lean) applies to
   conjugate phases $a,b$ of product one. The relation $a+b=1$, the
   critical condition on $a$, a live first-order response with gain $a$
   for some complementary motion, and existence of a null graph at
   $2a-1$ are equivalent. This uses both directions of the
   [internal graph theorem](../../incidence-line/README.md).
6. [The census](ParticleJointCensus.lean) finds the unique minimal family
   invariant under the shared motions that contains a given live joint
   reading. Its order $j$ forces the same counts $j+1,(j+1)^2$ for the
   [thermal projection](../../thermodynamics/ThermalProjectionCensus.lean)
   and the whole family. Within each order the counts agree even when
   the response gains differ.

## What is still open?

The [earlier paper](../../../papers/particles-compact-dual/tex/main.tex#L200)
motivates comparing what happens to a whole and its components. Its
[charge assignments](../../../papers/particles-compact-dual/tex/main.tex#L667)
are separate interpretation questions. There is no input list of particles
or charges here.

There are six representative rays in the displayed example. The [ray
classification](../orbits/README.md) applies to resolved lines. It does
not identify every section with such a line, or assign one ray to every
joint response. For instance $A^2$ and $A^2-B^2$ both have label $(2,-1)$
in the reference frame. Their values at $(1,0)$ agree and their values at
$(0,1)$ differ. The [oblique example](../traces/ParticleTraceOblique.lean)
also exhibits a live section that has no single gain.

A next intrinsic test is whether every nonzero joint component space is
minimal under **all** shared motions preserving the line of the recovered
quadratic. Requiring only exact preservation of $H$ leaves mixtures
such as $1+H$ fixed. Preserving its line allows changes of scalar and
retains the question of which mixtures can actually be separated.

The [two quarter-turns](../lines/README.md) preserve this line in the
reference frame. On $A^i B^j$ their exponents are $i+j$ and $j$ modulo
four. The [finite example](test_joint.py) checks that these distinguish the
ten monomials and that exchange groups them exactly as the joint responses
do. A proof of minimality would have to show that every nonzero invariant
subfamily contains an individual component and then all its exchanged
partners. A proper invariant subfamily would disprove minimality. Even a
minimality result would still require an argument for which families
represent elementary excitations. Identification with observed particles
and the derivation of their physical properties remain open.

## Verification

After [checking the trace package](../traces/README.md#verification),
run from the root of this copy

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/joint/check_joint.py
python3 -B particles/joint/test_joint.py
~~~

[The checker](check_joint.py) compares the locked input, binders, saved
proof graph and source hashes. It rejects importing the constructed
examples into the arbitrary-section argument. [The tests](test_joint.py)
include exact examples and deliberate changes to the proof graph.
With the prepared upstream data, pass `--prepared` to the checker to
rebuild the joint sources and replay both closures from empty kernels.
Use `--replay` to rebuild the upstream particle modules too. Both use the
shared single-worker guard.

The only direct import outside this folder is the local
[trace return](../traces/ParticleTraceReturn.lean). The general proof
uses the inherited logic and recovered arithmetic. The closed instance
inherits host natural numbers through the field construction in
`polar_closed`. These dependencies and the checker itself remain on the
[foundational elimination list](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

The [saved replay](../../verification/particle-joint/replay.txt) rebuilt
31 local modules against 539 prepared upstream modules. All 44 new
theorems and three definitions reported empty axiom lists. The replay
checked 7,558 declarations including 6,059 theorems. The general replay
without host natural numbers or the field model checked 4,285 declarations
including 3,597 theorems. Both figures include earlier packages.
The three input domains agreed with `polar_select`, the deliberately
damaged proof was rejected and all nine regression tests passed.
The guard capped one worker at 9,536 MiB. The highest observed resident
sample was 1,027,760 KiB. Five samples were unavailable.
