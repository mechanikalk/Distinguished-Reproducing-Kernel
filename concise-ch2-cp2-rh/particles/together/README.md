# When must the two fractional readings occur together?

[Public theorem](ParticleTogetherReturn.lean#L31) · [Assembly](ParticleTogetherFrame.lean#L34) · [Closed example](ParticleTogetherModel.lean#L30)

The [previous comparison](../probe/README.md) separated two kinds of
response. Either can occur alone. Here we move **both inputs** by the
same motion, repeat the comparison after a change of frame, and leave
the two multipliers independent. Within the coupling space, the live
tables that pass both comparisons are precisely

$$
\Phi(x,y)=\Delta(x,y) Z(y),\qquad
\Delta(x,y)=A(x)B(y)-B(x)A(y),
$$

with $Z$ a nonzero linear reading. Both multipliers must equal one.
Each of these tables has two nonzero components with the previously
measured responses $-1/3$ and $+2/3$. The full table has no single
response to that component measurement.

## What is being compared?

The [earlier paper](../../../papers/particles-compact-dual/tex/main.tex#L666)
suggests asking where the fractional values occur together. No texture,
particle list or charge law from the paper is used. The only input to
the public theorem is the [locked selection input](../../polarization/RHPolarSelection.lean#L46).
The theorem applies at every admitted unit $e$ and in either order of
the [critical pair](../factors/README.md). Values are compared by row
agreement, tables by equivalence of their output relations.

The [coupling theorem](../coupling/README.md) gives
$\Phi(x,y)=A(x)H(y)+B(x)J(y)$ with quadratic rows $H=\Phi(e,-)$ and
$J=\Phi(f,-)$. The two linear readings $A,B$ are against the marked unit
and its perpendicular companion. The [probe frame](../probe/ParticleProbeFrame.lean)
supplies the inverse motions $R,S$, with $R+S=1$. Their gains on $A,B$
are $(a,b)$ and $(b,a)$ with $a+b=ab=1$.

Two [definitions](ParticleTogetherTest.lean) express the questions.
Write $X=(x,y)$ and $TX=(Tx,Ty)$.

* `CoupledTrace` asks if $\Phi(RX)+\Phi(SX)=q\Phi(X)$ for every $X$.
* `CouplingMove` reads $\Psi(X)=\Phi(TX)$. Keep $R,S$ fixed and ask
  if $\Psi(RX)+\Psi(SX)=s\Psi(X)$ for every $X$.

Every compact table action $T$ gives a [unique pullback](ParticleTogetherPull.lean)
within the coupling space. Moving the probes as well would transport the
same equation. Here the second comparison can fail independently.

## Why two frames?

For $q=1$ the [first test](ParticleTogetherSingle.lean) is equivalent to
$\Phi(e,e)=\Phi(f,f)=0$. On each [axis](ParticleTogetherAxis.lean) the
cubic gain is $a^3+b^3=-2$. Conversely those two zeros give
[divisibility](ParticleTogetherDivide.lean) $H=BM$ and $J=AN$ for
linear $M,N$. The [opposite factors](ParticleTogetherTerm.lean) are
fixed since $ab=1$, and the remaining linear factor returns by $R+S=1$.

For example $A(x)A(y)B(y)$ and $B(x)A(y)^2$ both pass with $q=1$.
They share the nonzero diagonal $A^2B$ and have different fractional
responses. [Witnesses](ParticleTogetherWitness.lean) and the
[inverse motion](ParticleTogetherPair.lean) exhibit failure in either
direction when one comparison is omitted.

After the first test the diagonal is $AB(M+N)$. If both coordinates
of each of $Te,Tf$ are nonzero, the second unit test forces $M+N$ to
vanish on an entire frame, hence everywhere. This proves the
[four-point criterion](ParticleTogetherFour.lean) and its
[converse](ParticleTogetherCompare.lean). The argument works for any
such mixing action. The stronger statement about **unknown** gains
below uses an action from an exact area cycle.

## Why the gains cannot be chosen

An [exact cycle](../mean/README.md) supplies area actions $U,V,W$.
The [frame proof](ParticleTogetherFrame.lean) supplies an example and
shows that $U$ mixes the two axes for **every** such cycle. Take $T=U$.
The cyclic product, $UV=W$, rotates to $VW=U$ and $WU=V$.
The [rotation argument](ParticleTogetherRotate.lean) uses the same
$R$ that acts on the table. The three squares are $-1$.

1. Every coupling is [odd](ParticleTogetherOdd.lean) under simultaneous
   negation. Compare the first test at $X$ and $RX$. Since $R^2=-S$,
   the sum $\Phi(X)+\Phi(RX)$ is fixed by multiplication by $q$.
   If $q\ne1$, [cancellation](ParticleTogetherMinus.lean) gives
   $\Phi(RX)=-\Phi(X)$.
2. If both gains are equal, this sign change holds on both tables.
   The [short argument](ParticleTogetherGain.lean) then forces invariance
   under $W$, contradicting oddness and a nonzero entry.
3. Allow arbitrary $s$. Apply the second test at a preimage under $U$.
   Using the sign change of the **first** table, the
   [cyclic comparison](ParticleTogetherCycle.lean) yields
   $$
   \Phi(VX)-\Phi(WX)=\Phi(WX)-\Phi(UX)=\Phi(UX)-\Phi(VX)=s\Phi(X).
   $$
   The three differences sum to zero. Since three is nonzero, all
   three readings agree. Now $WU=V$ and surjectivity of $U$ give
   $\Phi(WX)=\Phi(X)$. Applying $W$ twice contradicts a live entry.
   Thus [$q=1$](ParticleTogetherFree.lean).
4. [Pulling back twice](ParticleTogetherDouble.lean) gives $-\Phi$,
   which has the original gain. [Apply the argument again](ParticleTogetherIndependent.lean)
   to obtain $s=1$.

The [joint equivalence](ParticleTogetherBlock.lean) now gives exactly
$q=s=1$ and a zero diagonal. Requiring some gain in every compact
frame, allowed to vary by frame, [selects the same family](ParticleTogetherSelect.lean).
The zero table satisfies the unit tests too. Uniqueness of the gains
requires a nonzero entry.

## What the components measure

The [area factorization](../alternating/README.md) recovers a unique
linear $Z$ from the zero diagonal, and constructs the coupling for
every $Z$. [Both rows](ParticleTogetherRows.lean) must be live on any
nonzero such table. More strongly, [every nonzero first input](ParticleTogetherPoint.lean)
has a nonzero output for some second input. This allows individual
entries to vanish, including the entire diagonal.

[Resolve the first input](ParticleTogetherBoth.lean) and probe each
component against $A$. The motion sum on $A^2$ is $a^2+b^2=-1$ and on
$AB$ it is $2ab=2$. The [quadratic count](../../thermodynamics/ThermalProjectionCensus.lean)
is three. Thus $A(x)B(y)Z(y)$ reads $-1/3$ and $-B(x)A(y)Z(y)$ reads
$+2/3$. The minus in the latter term belongs to the area. Multiplying
a nonzero component by $-1$ leaves its response unchanged. No single
such gain works on their sum, [even after transporting the probe](ParticleTogetherTransport.lean).

If the full table also has definite joint weight, [two lines](ParticleTogetherFamilies.lean)
remain, each unique up to scale. Both exist. The last column uses the
[separate additive reading](../composition/README.md) calibrated on the
two primitive measurements, $i-j/3$ at order $j$ and weight $i$.

| Table | Factors in each term | Weight | Additive reading |
|---|---|---:|---:|
| $\Delta(x,y)A(y)$ | two $A$, one $B$ | 1 | 0 |
| $\Delta(x,y)B(y)$ | one $A$, two $B$ | 2 | 1 |

Mixtures with no definite weight also exist. The two lines exhaust
only the definite cases. The additive reading refers to the factor
positions of the two terms. Their common diagonal cancels.

## Scope and remaining choices

The result characterizes a family inside the solution. The existence
of this family, the joint equivalence, the two nonzero components and
the examples all follow with the original input. No proof yet requires
a physical state to be a coupling with such a trace in two frames, or
to have definite weight. Other couplings have explicit witnesses.
An [exact control outside Lean](examples.py) tests the earlier
[quadratic pairing](../metric/README.md). Write $G_\Phi$ for the Gram
matrix of the two quadratic rows. For $Z=A,B$, respectively, $6G_\Phi$
is diagonal with entries $(1,2)$ and $(2,1)$. Hence
$2(G_{\Delta A}+G_{\Delta B})=I$. Replacing the minus in $\Delta$
by a plus preserves both matrices while giving nonzero diagonals.
A test of these two Gram matrices alone loses the relative sign.
The cross term for $Z=pA+qB$ in $6G_\Phi$ is $-p\bar q$ for the
area and $+p\bar q$ for the symmetric example. But reflecting the second input alone negates
the mixed quadratic coordinate in *every* row. It preserves the Gram
matrix of all four rows, including cross pairings, and still destroys
the zero diagonal. Thus the relative identification of the two inputs
matters even when testing mixed readings.

Another exact control starts with an arbitrary linear assignment $Z\mapsto
F_Z$ into the six coefficients. For the determinant-one actions $R,U$,
ask whether $F_Z(Tx,Ty)=F_{Z\circ T}(x,y)$. On the finite examples
the twelve coefficients have four freedoms under $R$, six under $U$,
and one under both. The area assignment spans the last line. The next
question is whether the same uniqueness holds for every exact cycle
and whether such a transport law follows for a naturally supplied
assignment. These rank computations are exploratory and are absent
from the Lean premises.

The partial analogy with up and down quarks concerns the relative
fractions and their additive combinations. Changing the reference
exchanges which direction gets which value. Identifying this operation
as electric charge, or the components as physical particles with color,
spin or confinement, requires further evidence.

## Dependency boundary

The only direct Lean import from outside this package is the local
[probe entry](../probe/ParticleProbeReturn.lean). The [public proof](ParticleTogetherReturn.lean)
obtains the solution from `polar_select`, derives the arithmetic, critical
phases and common frame, and proves the result before recording it.
The [closed example](ParticleTogetherModel.lean) uses `polar_closed` and
recovers the original conditions. Its inherited field construction
uses natural numbers. The general proof uses the [existing host rules](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md#lean-is-the-checker)
including quantification, case analysis and elimination of witnesses.
Lean and its kernel remain trusted. Neither the examples nor any
external particle data supply proof terms.

## Verification record

The [guarded replay](../../verification/particle-together/replay.txt)
rebuilt the 29 modules with 886 prepared local suppliers. All 35 new
theorems and both definitions reported empty axiom lists. Replay in an
empty kernel checked 8,090 declarations and 6,573 entire theorem
statements. The input domains matched `polar_select`. The deliberately
corrupted existence proof was rejected. The independent general replay
covered 4,799 declarations without `Nat` or the field model. The public
theorem itself reaches 4,269 declarations, including 3,618 theorems,
and adds no host dependency to the locked foundation.

One Lean worker ran at a time under the 9,536 MiB guard. Peak sampled
resident memory was 1,304,704 KiB. The guard reported four unavailable
samples and retried the replay driver once. The retry completed.
The datum lock and seven tests, the thermal inventory and 134 tests,
and the probe inventory and nine tests passed. The [earlier standalone
thermal replay](../../verification/particle-rotations/thermal-replay.txt)
remains the reference for the unchanged thermal package. The current
particle replay checked all the thermal declarations it uses.

From the root of this copy run the saved checks with

```sh
python3 -B particles/together/check_together.py
python3 -B particles/together/test_together.py
```

The checker accepts `--prepared` to rebuild the new package using the
prepared local modules and `--replay` to rebuild the local suppliers
as well. Both need the project compiler and base proof archive. The
[saved inventory](../../verification/particle-together/summary.json)
records 969 input fingerprints. The [audit tests](test_together.py)
challenge the input, host dependencies, 202 direct dependencies and
27 prohibited dependencies. The [six exact controls](examples.py)
include 142 frame changes per orientation and 48 area actions across
both orientations. They supply no data to Lean.
