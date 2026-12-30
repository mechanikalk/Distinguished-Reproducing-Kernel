# What the three turns do to the two original readings

[General statement](ParticleTurnsReturn.lean#L33) · [Inhabited example](ParticleTurnsModel.lean#L31) · [Simultaneous test](ParticleTurnsJoint.lean)

The same two fractions occur twice. The [return average](../thirds/README.md)
measures $-1/3$ and $2/3$ on the square and the mixed product. Take
any one of the three maps fixed by [exact composition](../closure/README.md).
Its two diagonal entries have **ordinary square $-1/3$** and **squared
norm $1/3$**. Its two off-diagonal entries have **squared norm $2/3$**.
Each map preserves both kernel faces. Each mixes the original two
linear readings while fixing one quadratic and negating the other two.

## What enters the proof

The [locked datum](../../polarization/RHPolarSelection.lean#L46) supplies
the relation, a positive entry and two return equalities. The
[frame proof](ParticleTurnsFrame.lean) keeps the same witnesses for
the fractions, axes, critical gap and outputs. All equalities of points
are equalities of rows. The only new proof declarations are theorems.

At an admitted unit $e$ with perpendicular companion $f$, write $A,B$
for pairing with $e,f$. Write $H,I,J$ for the three quadratics in the
cycle and $\Delta$ for signed area. To a quadratic $H$ the
[area construction](../area/README.md) assigns the unique output
$L_H x$ satisfying

$$
\Delta(L_H x,y)=H(x+y)-H(x)-H(y).
$$

The public theorem quantifies over **every** cycle with an
exchange-symmetric first reading of mean one. It retains the earlier
test for when $L_H L_I$ is represented by any quadratic. Exactly two
starting graphs pass this test in the specified class. The [witnesses
and their neighbors](ParticleTurnsReturn.lean#L169) exist at either
ordering of the phases. For each passing cycle, write $h$ for the
difference of the two critical phases. There is a unique live $s$
with $sh=1$ for which

$$
P=L_{sH},\qquad Q=L_{sI},\qquad T=L_{sJ},\qquad
PQ=T,\quad QT=P,\quad TP=Q.
$$

Here $Q$ in the displayed calculation names a map. In Lean the letter
$Q$ names the starting relation. Products apply the rightmost map
first. Each map squares to reversal of the input. The rest of this
page concerns these cycles. The proof supplies the cycles
and their scale from the original input.

## Why the same thirds reappear

Let $l,d,p$ denote the three rows with $3l=-1$, $3d=1$ and $3p=2$.
The [original calculation](../thirds/ParticleThirdBalance.lean) gives
$d+l=0$ and $d+p=1$. The conclusion uses the same rows $l,p$ that supply the two
earlier return gains.

1. The [critical comparison](../factors/ParticleFactorGap.lean)
   gives $h\bar h=3$. Taking norms of $sh=1$ gives
   [$s\bar s=d$](ParticleTurnsNorm.lean).
2. The [gap equation](../closure/ParticleClosureGap.lean) applied at
   $l$ gives $h(hl)=3d=1$. Thus $hl=s$, and multiplying by $s$ gives
   [$s^2=l$](ParticleTurnsSigned.lean). The minus sign comes from
   the skew phase gap.
3. The cyclic mean is the mixed coefficient of each of $H,I,J$.
   Reading at $e$ gives [the first coordinate](ParticleTurnsEntry.lean)
   of $Pe$ equal to $s$. Symmetry of the polarized quadratic gives
   $\Delta(Pe,f)=\Delta(Pf,e)$. Thus the second coordinate of $Pf$
   is $-s=\bar s$. The same proof applies at the other two quadratics.
4. Each output of a unit frame point has norm one by the table action
   proved below. The [remaining coordinate](ParticleTurnsMix.lean)
   must have squared norm $1-d=p$. Both off-diagonal coordinates
   are nonzero. Consequently none of the three turns can act by a
   scalar on either $A$ or $B$.

For each of the turns, the array of squared coordinate norms with
columns indexed by the two input probes is therefore

$$
\begin{pmatrix}1/3&2/3\\2/3&1/3\end{pmatrix}.
$$

The signed square and the squared norm of a diagonal entry are
different measurements. The proof derives both, without declaring a
rule for assigning electric charge.

## Why the turns preserve the two faces

The [pinned perpendicular reversal](../primitive/ParticlePrimitiveReverse.lean)
$Z$ takes $e$ to $f$. Its existence follows from the recovered frame.
[Calculating on the two linear readings](ParticleTurnsPair.lean) gives

$$
\Delta(x,Zy)=\langle x,y\rangle,\qquad
\Delta(Zx,Zy)=\overline{\Delta(x,y)}.
$$

At a selected starting graph, partner reversal gives
$H(Zx)=-\overline{H(x)}$. The [same inverse gap](ParticleTurnsPartner.lean)
cancels this sign, so $(sH)(Zx)=\overline{(sH)(x)}$. Transport the
[area equation through reversal](ParticleTurnsReverse.lean) to get
$PZ=ZP$ on rows. Independently, symmetry and $P^2=-1$ give
[$\Delta(Px,Py)=\Delta(P(Py),x)=\Delta(x,y)$](ParticleTurnsArea.lean).
It follows that

$$
\langle Px,Py\rangle=\Delta(Px,PZy)=\langle x,y\rangle.
$$

[Totality and saturation](ParticleTurnsAction.lean) turn this into
actions on both tables, including surjectivity. The [original cycle
motion](ParticleTurnsCycle.lean) transports the conclusion to $Q,T$.

## Which gains can occur together?

For a shared motion $U$, let $D$ be its signed area multiplier.
Ask whether $H(Ux), I(Ux), J(Ux)$ are respectively constant multiples
of $H(x), I(x), J(x)$ at every input. The [answer in both
directions](ParticleTurnsClassify.lean) is

$$
(D;\,Da,Db,Dab),\qquad D\bar D=1,\qquad a^2=b^2=1.
$$

For necessity, [transport the area equation](ParticleTurnsTransport.lean).
A gain $Da$ for $H$ gives $PU=aUP$. The same holds with $Q,T$ and
their relative gains. Squaring and [multiplying the equations](ParticleTurnsMultiply.lean)
at an inverse image of the unit forces each square to be one and the
third gain relative to $D$ to be the product of the first two.

For sufficiency, the product relations imply that exchanging two
different turns negates the output. The [diagonal area
equation](ParticleTurnsGain.lean) transfers these signs back to the
[original quadratics](ParticleTurnsSigns.lean).

| Unit determinant witness | $H$ | $I$ | $J$ |
|---|---:|---:|---:|
| Identity | $+$ | $+$ | $+$ |
| $P$ | $+$ | $-$ | $-$ |
| $Q$ | $-$ | $+$ | $-$ |
| $T$ | $-$ | $-$ | $+$ |

A [central motion](ParticleTurnsPhase.lean) from a square root of
$D$ supplies every allowed common multiplier. Either root works.
The theorem classifies the measured gain triples. It leaves open
whether two motions with exactly the same gains and determinant
must agree up to overall sign.

## Particle interpretation and the next test

The [earlier paper](../../../papers/particles-compact-dual/tex/main.tex)
motivated the question about three directions. No external list
enters the calculation. The [six distinct two-input graphs](../area/ParticleAreaFrame.lean#L33)
come from combining either linear reading with any of the three
quadratics. The new proof distinguishes acting on the quadratic
slot from acting on both slots. An individual turn preserves the
three quadratic lines and mixes both linear readings. One cannot
assign a fixed first-slot label to each joint transformation without
justifying how the two inputs move.

The first selection question remains whether the relationships in the
datum require precisely this observation class for a particle. In the
[examples](test_turns.py), removing exchange symmetry lets a triple
close while losing the original pairing. A further internal test is
whether enforcing the pairing and closure together recovers the
exchange condition up to a change of frame. The results here identify
neither physical quarks nor a charge observable, color symmetry or a
complete particle spectrum.

## Verification and remaining dependencies

The only upstream proof import is [ParticleClosureReturn](../closure/ParticleClosureReturn.lean).
The general argument retains the locked [host rules](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#lean-is-the-checker),
including quantification over predicates, equality, connectives,
elimination rules and the Lean kernel. The closed example inherits
natural numbers and the existing field realization through
`polar_closed`. Neither proof supplies an independent replacement
for that checking machinery.

Run in the separate copy with the prepared compiler and base archive.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B particles/closure/check_closure.py
python3 -B particles/closure/test_closure.py
python3 -B particles/turns/check_turns.py
python3 -B particles/turns/test_turns.py
~~~

Use `--prepared` with the [turns checker](check_turns.py) to
rebuild these modules against matching prepared suppliers and replay
the proof dependencies in an empty kernel. Use `--replay` to
rebuild the particle suppliers as well. Run guarded jobs one at a time.
The Python examples use exact arithmetic and supply no proof data.

The [recorded replay](../../verification/particle-turns/replay.txt)
rebuilt all 22 new modules against 740 matching prepared modules.
All 33 new theorems reported empty axiom lists. The general entries
replayed 4,588 declarations and 3,884 theorems without host natural
numbers or the field model. With the closed examples the empty
kernel replayed 7,871 declarations and checked 6,356 full theorem
statements. The three input domains matched `polar_select`.
The corrupted existence proof failed as intended.

One worker ran under the 9,536 MiB allocation and resident limits.
The highest recorded sample was 1,161,472 KiB. Two samples returned
zero after the axiom reports for the action and model modules.
Both checks completed successfully. The recorded maximum covers
available samples only.

The [archive](../../verification/particle-turns/summary.json)
matches the replay and its 808 fingerprints. The seven exact
examples and four audit tests passed, including changes to the
premises, dependency graph and host rules. The upstream checks
covered the datum lock and seven tests, the thermal inventory and
134 tests, and the closure inventory and ten tests. The 3,278 files
at thermal checkpoint `64f7a1f61` matched, as did the four
compared input and critical-line files at `4fe8bb34e`.
The [separate thermal replay](../../verification/particle-products/thermal-replay.txt)
is an earlier run. This replay rechecked the thermal dependencies
used here.
