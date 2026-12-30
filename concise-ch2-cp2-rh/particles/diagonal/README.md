# What does exact return of the diagonal force?

**Two readings suffice and one cannot work.** In the compact column span, two readings preserve the diagonal at every point exactly when they recover all pairwise comparisons. Every successful pair has perpendicular unit labels, one shared symmetry class and the same operator gain $1/2$ on both components. This classifies a means of reconstructing the kernel. A particle species has yet to be derived.

The [public theorem](ParticleDiagonalReturn.lean#L36) starts with the original positive entry and the two return equalities of [polar selection](../../polarization/RHPolarSelection.lean#L46). For every admitted unit it constructs the common solution, its two tables, a frame, and an example of two distinct readings that work. The [closed theorem](ParticleDiagonalModel.lean#L30) exhibits the whole conclusion in one model. All scalar equalities are agreements of rows. All comparisons of tables use the original values and unit.

## The question

The [earlier paper](../../../papers/particles-compact-dual/tex/main.tex#L191) asks when actions on components reconstruct a common state. The [previous calculation](../squares/README.md) starts with a reversal and compares a compact section to its partner at one unit. It also tests centering and closure of the square. Can we recover these properties simply by comparing the diagonal everywhere?

Take any two members $F,G$ of the span of the compact columns. The span supplies total readings compatible with equality of rows. Write $N(a)=aa^*$. The only new definitions are [JointNorm and DiagonalPair](ParticleDiagonalRead.lean), the sum of two squared magnitudes and the following test at every input $x$,

$$
N(F(x))+N(G(x))=\langle x,x\rangle.
$$

The [equivalence](ParticleDiagonalExact.lean) says that membership in the span together with this test is necessary and sufficient for

$$
F(x)F(y)^* + G(x)G(y)^*=\langle x,y\rangle
\qquad\text{for every }x,y.
$$

In the reverse direction, full recovery includes total output rows. Its label theorem supplies membership in the span. The diagonal test alone would say nothing at inputs with missing outputs.

One can even [use the table entries directly](ParticleDiagonalKernel.lean). In any unit frame, ask at each $x$ for a point $y$ whose coordinates read $F(x),G(x)$ and whose compact diagonal entry equals that of $x$. No map assigning all the witnesses is an input. The compact diagonal is $(1+\langle x,x\rangle)^3$. For two positive bases $a,b$ with equal cubes, [cancelling the positive factor](ParticleDiagonalCube.lean) $a^2+ab+b^2$ gives equal bases. This reduces the table test to the displayed norm identity. The whole graph matching the coordinates is then a motion of both tables. Conversely a motion of either table gives the full comparison.

## Why the off-diagonal entries follow

1. At zero, a sum of two squares vanishes only if both vanish. The [compact expansion](ParticleDiagonalLinear.lean) on a ray therefore has the form $s b+s^2 c+s^3 d$ for the pair of readings, where $b,c,d$ each have two components.
2. Write $B,C,D$ for the joint squared magnitudes of these coefficient pairs and $u=ss^*$. The [opposite samples](ParticleDiagonalOdd.lean) at $s,-s$ cancel the mixed terms with even and odd exponents. The recovered [quarter-turn](ParticleDiagonalTurn.lean) preserves $u$ and changes the sign of $s^2$. Combining the two opposite samples with the two rotated samples cancels the remaining mixed terms. For nonzero $u$ this gives
   $$
   B+uC+u^2D=\langle x,x\rangle .
   $$
3. [Squared radii one and two](ParticleDiagonalRadius.lean) both exist in the recovered arithmetic. Agreement gives $C+3D=0$. Properness of sums of squares kills both coefficients in both readings. The entire pair has [first order](ParticleDiagonalRay.lean). The calculation uses the exact cubic expansion of the compact columns. Every choice of quarter-turn gives the same conclusion.
4. The [primitive label theorem](../primitive/README.md) now gives two labels. Write $U,V$ for their squared lengths. Sampling a unit direction perpendicular to the second label and completing the frame gives $U=1+p$ and $p+V=1$ for a square $p$. Exchanging the readings gives $V=1+r$ for another square $r$. Thus $p+r=0$. Both labels have length one. Testing at the first label forces the mixed reading to vanish. This [perpendicular frame](ParticleDiagonalBasis.lean) recovers the full pairing.

## What else follows for this same pair?

* **Minimality.** A [single reading](ParticleDiagonalSingle.lean) would work with the blank reading appended. Its first-order label has a perpendicular unit where the entire output vanishes. Existence of a successful pair follows from the earlier [reversal construction](../squares/ParticleSquareComplete.lean#L55).
* **Partners.** The [closure theorem](ParticleDiagonalClosure.lean) recovers a reversal returning the unit on both tables, centering, both compact squares and the impossibility of a single scalar ratio. The two labels read $(1,0)$ and $(0,1)$. The reversal need not be unique.
* **Symmetry.** For any two successful ordered pairs, the [graph matching both outputs](../squares/ParticleSquareMotion.lean) is the unique common motion matching them, up to equivalence of graphs. Choosing a frame does not split this one class.
* **Thermodynamics and critical comparison.** The unit shell has two projection reports and four ordered reports. The [operator](../contrast/README.md) with order agreement and zero projection trace acts on each reading with gain $1/2$. For a given primitive label, completion is equivalent to the critical spread, agreement of the reflected column readings, and existence of the internal null comparison. The public proof uses the recovered calibration and thermal counts. Neither the gain nor the critical condition is assumed to prove the diagonal equivalence.

## Boundary and open implication

[Conjugate just the first coordinate](ParticleDiagonalOutside.lean). This gives total output rows and preserves the sum of squared magnitudes everywhere. At a quarter-turn of the first unit it gives the opposite phase to that forced by first order. It lies outside the compact span and fails full recovery. Even within the span, checking just the two basis points and zero would allow the two squared coordinates, which fail elsewhere.

The two primitive readings generate the [ten lines at a reference](../lines/README.md). The [six motion classes](../orbits/README.md) classify the lines with the specified scalar responses. An oblique product already escapes that list. The present result removes a choice of primitive coordinates up to shared motion. It does not force every state of interest to be one of those lines.

The [product theorem](../products/ParticleProductReturn.lean#L95) already detects a complete pair of individually completable readings from the perpendicular zeros of its product. Here the same condition becomes exact recovery of the diagonal. A finer question concerns the factors themselves. If two complete pairs have identical products at every input, are their readings equal up to interchange and reciprocal unit phases? A counterexample would have two inequivalent normalized factorizations of the same product. Even such a factorization result would leave the physical interpretation of the product and assignments of species, mass, charge and spin open.

## Verification

After the [preceding package](../squares/README.md#scope-and-checks), run from this copy

~~~sh
python3 -B particles/diagonal/check_diagonal.py
python3 -B particles/diagonal/test_diagonal.py
~~~

The [checker](check_diagonal.py) validates saved proof records, source hashes, the datum lock, required dependencies and the absence of imported conclusions in the diagonal argument. The [tests](test_diagonal.py) include exact scalar examples and deliberately changed dependencies. Add `--prepared` to the checker to rebuild the new Lean modules against matching upstream modules and replay the closures in independent kernels. Use `--replay` to rebuild earlier particle modules too. Both need the [prepared compiler and base proofs](../README.md#verification-of-the-scaling-and-shell-results).

All direct imports are local. The general proof uses recovered scalar arithmetic. The closed example uses the earlier field construction and host natural numbers through `polar_closed`. Lean logic, its kernel and the underlying proof data remain part of the [foundation boundary](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

### Checked results

The [independent replay](../../verification/particle-diagonal/replay.txt) rebuilt all 19 new modules against 467 source-matched upstream modules. All 41 theorems and the two definitions reported empty axiom lists. The three public binder domains matched `polar_select`. The example has no open binders. A deliberately corrupted proof was rejected.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| Diagonal equivalence | 1,220 | 977 |
| Public theorem | 3,820 | 3,173 |
| Closed example | 7,074 | 5,616 |
| Combined general proofs without host natural numbers or the field model | 4,141 | 3,462 |
| Full empty-kernel replay including examples | 7,411 | 5,921 |

All nine package tests passed, along with the datum lock and seven lock tests, the saved thermodynamics inventory and 134 thermal tests. The [earlier thermal replay](../../verification/particle-products/thermal-replay.txt) remains separate. All 3,278 tracked files at the thermal checkpoint and the four checked critical-line sources were unchanged. One worker ran under the shared 9,536 MiB guard. Peak observed RSS was 972,512 KiB, with one sample unavailable.
