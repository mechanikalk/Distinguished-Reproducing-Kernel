# What adds when we multiply the primitive readings?

The [public statement](ParticleCompositionReturn.lean) starts at the
[original input](../../polarization/RHPolarSelection.lean#L46). It
constructs the comparison at every admitted unit and for either ordering
of the recovered critical phases. A [closed instance](ParticleCompositionModel.lean)
realizes the result.

## Two questions about the same experiment

Let $A$ be the linear reading against the unit $e$. Let $B$ be its
perpendicular companion recovering the pairing. The [same two motions](ParticleCompositionFrame.lean)
act on all three products. Write $C$ for the [measured contribution
per report](../thirds/README.md). At one common input the ten
representatives below all read one. Throughout, equality means agreement
of recovered rows.

$$
C(A^2)=-1/3,\qquad C(AB)=2/3,\qquad C(B^2)=-1/3.
$$

**Can these be the sums of values carried by their factors?** No.
The [obstruction](ParticleCompositionSum.lean) allows the two unknown
values to be arbitrary. If $2a=2b=-1/3$, then $a=b$ and $a+b=-1/3$.
The mixed value fails this test. No choice of two primitive values can
repair the discrepancy.

**What does a primitive reading give against one fixed reference?**
Use the already marked $A$ each time. This measures $C(A^2)$ on $A$
and $C(AB)$ on $B$. Call those values $n$ and $p$. The difference
$p-n=1$ and the cancellation $2n+p=0$ follow from the quadratic
calculation. No target numerical value is supplied to the measurement.
We can now ask if those two readings extend additively to actual products.
This question has exactly one answer on all attained positions.

## The product law

[Position](ParticleCompositionPositions.lean) is a scaling order $j$
together with a thermal projection report $i$. The earlier motions
fixing the unit give $i$ its meaning as a transverse exponent. Every
position has a live representative and a product that remains live in
the compact span adds both indices. No assumption of closure of the
span under arbitrary products is used.

[ProductReading](ParticleCompositionSum.lean) tests single-valuedness,
agreement on rows and addition of readings on represented products.
It supplies no primitive values or proposed formula. [A candidate](ParticleCompositionSum.lean)
works by distributivity. [Uniqueness](ParticleCompositionUnique.lean)
uses the actual product graphs before exhausting the thermal reports.
Squaring the unit section forces its value to vanish. The product graphs
then propagate the two measured readings to every position. The result
is

$$
q(j,i)=i-\frac j3.
$$

This formula gives $q$ on a position. In particular $q(A^2)=-2/3$
while $C(A^2)=-1/3$. Using $C$ as a measurement on the variable factor
and using $q$ on the product are different operations.

| Order | Representatives in increasing transverse index | Additive values |
|---:|---|---|
| 0 | $1$ | $0$ |
| 1 | $A,B$ | $-1/3,2/3$ |
| 2 | $A^2,AB,B^2$ | $-2/3,1/3,4/3$ |
| 3 | $A^3,A^2B,AB^2,B^3$ | $-1,0,1,2$ |

These are the ten [resolved positions at the unit](../lines/README.md).
Superpositions can fail to have one position. This calculation treats
the variable with the unit as reference throughout. Interchanging which
direction serves as reference interchanges the two primitive values.

## What else singles out the reading?

The [reverse implication](ParticleCompositionCenter.lean) uses the
same additive candidate. If the primitive step is one and the marked
factor times the fixed mixed quadratic has value zero, the candidate
agrees with both primitive measurements. Conversely the measurements
already force both conditions. A common shift of the primitive values
keeps the step alone. Rescaling both keeps the zero alone.
[The complete table](ParticleCompositionNeutral.lean) shows $A^2B$
is the only nonconstant neutral position.

There are two further checks.

* The [cubic comparison](ParticleCompositionCubes.lean) tests
  the independently measured sum of the two motion readings. The
  mixed cubics have gain $1$ and additive values $0,1$. The pure
  cubics have gain $-2$ and additive values $-1,2$. The [transfer
  proof](ParticleCompositionTrace.lean) extends the comparison
  from representatives to any live section at a given position.
  No branch has been discarded.
* For an actual [partner reversal](ParticleCompositionMirror.lean),
  the transverse indices sum to $j$, so their additive readings sum
  to $j/3$. This provides a test against interpreting that reversal
  as charge conjugation. A sign change would require zero sum.

The two phases are on the [internal critical line](../../incidence-line/README.md).
Their squared separation and the [quadratic projection count](../../thermodynamics/ThermalProjectionCensus.lean)
agree at three. The dependency through
[the census](../thirds/ParticleThirdCensus.lean) precedes the additive
extension. The critical null graph and the product proof share the
recovered phases. The null graph by itself does not imply additivity.

## Physical question

The [earlier paper](../../../papers/particles-compact-dual/tex/main.tex#L666)
suggests testing charges. It supplied no labels, texture or charge formula
to this argument. The two primitive directions are candidates for the
up-type and down-type distinction. There is a specific open implication.
Do the symmetries and composition of physical states require the
unit-referenced measurement and its additive extension? Identifying
a physical preparation and a conserved observable would be evidence
toward that claim. A different observable reproducing the same
physical comparisons while changing those readings would challenge it.

The order-three product is a commutative section product. It does
not exhibit three independent color states, spin, confinement or a
bound state. The cancellation of the mixed cubic alone identifies
no particle. The [reversal test](ParticleCompositionMirror.lean)
also precludes a direct identification of that reversal with
negation on the primitive pair.

## Verification

After the [thirds checks](../thirds/README.md#verification), run in
this separate copy

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/composition/check_composition.py
python3 -B particles/composition/test_composition.py
~~~

The [checker](check_composition.py) locks the original sources, checks
the full statements and binder domains and audits the dependencies.
The [tests](test_composition.py) use exact rational comparisons and
mutations of the proof graph. The checker accepts `--prepared` to
compile this package and replay the closures against matching
upstream proof data, or `--replay` to rebuild upstream particle sources
as well. The only direct mathematical import outside this directory
is the local [thirds return](../thirds/ParticleThirdReturn.lean).
The general proof retains the original Lean logic and predicate
quantification. The model reaches host natural numbers through
`polar_closed`. These foundations and the checker remain on the
[elimination list](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

The [independent replay](../../verification/particle-composition/replay.txt)
rebuilt 13 modules against 578 prepared upstream modules. All 19
theorems and two definitions reported empty axiom lists. The combined
replay checked 7,590 declarations and 6,088 theorem statements. The
general replay without host natural numbers or the field model checked
4,315 declarations including 3,624 theorems. The three binder domains
matched `polar_select` and the kernel rejected the corrupted proof.
All eight tests passed. The guard used one worker capped at 9,536 MiB.
The highest observed resident sample was 1,010,400 KiB. Four samples
were unavailable.

The upstream checks covered the datum lock, seven lock tests, 6,352
saved thermodynamics theorem statements, 134 thermodynamics tests,
the thirds archive and eight thirds tests. The 3,278 tracked files in
the thermodynamics checkpoint `64f7a1f61` matched byte for byte, as
did the four checked input and critical-line sources at `4fe8bb34e`.
The replay above includes the dependencies of this package. The full
standalone thermodynamics build was not repeated.
