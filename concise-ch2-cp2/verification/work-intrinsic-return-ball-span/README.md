# The scalar field visible inside the open ball

[Exact image](ReturnBallRange.lean#L97) · [Six readings on the original labels](ReturnBallTotal.lean#L47) · [Two solutions](ReturnBallPair.lean#L50) · [Inventory](ball-inventory.md) · [Historical search results](search/README.md)

## What the domain restricts

Let \(F\) be the recovered scalar line, \(t^*\) the adjoint of \(t\), and \(1\) the distinguished unit. The [prior package](ReturnProduct.zip) proved that the compact and interior reciprocal **diagonals** have the same range. Closing either diagonal range under differences gives the self-adjoint line \(F^+=\{t:t=t^*\}\).

Now allow the two reciprocal inputs to differ, keeping both strictly inside the ball. The exact set of readings is
\[
 \mathcal B=\{t^3:t\in F,\quad t+t^*>1\}.
\]
In familiar complex coordinates this is the image of the strict half-plane \(\operatorname{Re}t>1/2\) under cubing. The condition is existential in the cube root. The unrestricted algebraic reciprocal table assigns zero at the pole. [Zero cannot occur inside the ball](ReturnBallReversal.lean#L71).

| Case | Exact restriction |
| --- | --- |
| Two points anywhere inside the ball | \(\mathcal B\) |
| Both points on the same distinguished axis inside the ball | The same \(\mathcal B\) |
| A nonnegative self-adjoint target \(d\) | [Attained](ReturnBallPositive.lean#L128) iff \(d>1/8\) and \(d\) is a cube in \(F\) |
| A nonpositive self-adjoint target \(-w\), \(w\ge0\) | [Attained](ReturnBallNegative.lean#L75) iff \(w>1\) and \(w\) is a cube in \(F\) |

The inequalities are strict. The [lower positive threshold](ReturnBallPositive.lean#L114) is constructed by halving the recovered unit and cubing. The negative branch uses a [unit scalar of trace one](ReturnBallRotation.lean#L50) whose cube is the negative unit. Multiplying it by \(b>1\) gives a valid factor for the target \(-b^3\). For a self-adjoint cube in the half-plane, [the two cases are exhaustive](ReturnBallBranches.lean#L91).

### How the range is recovered

Write \(z\) for the pairing of the two input points. The [Gram bound](ReturnBallCauchy.lean#L67) gives \(|z|^2<1\). Conversely, for any such scalar \(z\), [choose](ReturnBallFactor.lean#L50) a self-adjoint \(y\) with squared radius \((1+|z|^2)/2\), then set \(x=z/y\). Both points are interior and on the axis. This proves the [pairing range](ReturnBallRange.lean#L49).

The reciprocal factor \(t\) satisfies \((1-z)t=1\). The [trace calculation](ReturnBallTrace.lean#L70) compares \(|t-1|^2\) and \(|t|^2\), giving \(|z|^2<1\) exactly when \(t+t^*>1\). The argument uses only the recovered order and scalar equations. [Cubing and inversion](ReturnBallBase.lean#L85) give the actual reading. A marked return law, its start conditions and the observation laws suffice for the coordinate form of the theorem.

## Six readings generate every scalar

Every \(x\in F\) is a difference of two second differences, each using three actual interior readings. For a scalar \(a\) in the strict half-plane define
\[
 D(a)=[(a+2)^3-(a+1)^3]-[(a+1)^3-a^3]=6(a+1).
\]
[Choose](ReturnBallShift.lean#L79) a self-adjoint \(a\) so that both \(a\) and \(a+x/6\) lie in the half-plane. The choice uses the sign of \(x/6+(x/6)^*\). There is no Archimedean approximation step. Then
\[
 x=D(a+x/6)-D(a).
\]
The [witness construction](ReturnBallDifference.lean#L107) uses division by six to find suitable inputs. The [resulting expression](ReturnBallDifference.lean#L48) uses only the six labels and differences. Repetition is allowed.

The [theorem on the original labels](ReturnBallTotal.lean#L47) takes only a formal solution in the sense of `rf_solution` and the label being tested. It transports the calculation back from a recovered frame. Every [difference-closed collection containing these readings](ReturnBallTotal.lean#L70) contains all scalars. In particular, no proper subfield of the chosen \(F\) contains them all. In a recovered frame, [forming grid points](ReturnBallGrid.lean#L46) then reaches every point. For a scalar embedding lifted on the grid, covering the [interior output labels](ReturnBallGrid.lean#L66) or the [interior axis inputs](ReturnBallGrid.lean#L83) is equivalent to covering the entire plane.

There is a [pair of interior axial inputs](ReturnBallReversal.lean#L49) whose reading changes upon reversal. In the recovered frame those readings are [adjoints of each other](ReturnBallSkew.lean#L49) and decompose as \(a+i\) and \(a-i\), with \(a^*=a\), \(i^*=-i\), \(i\ne0\). Here \(i\) denotes the skew component. The theorem does not assert that its norm is one. Thus off-diagonal comparisons detect a direction that diagonal readings alone do not supply.


## Two different fields support both domains

Let \(S(H)\) denote closure of an ordered field \(H\) under square roots of nonnegative elements. The [joint construction](ReturnBallPair.lean#L50) uses the two planes over
\[
 F_0=S(\mathbb Q)[i],\qquad F_1=S(\mathbb Q(\sqrt[3]{2}))[i],\qquad i^2=-1.
\]
Here \(i\) is the adjoined root. Each plane has both the compact table \(K=(1+h)^3\) and the reciprocal table \(L=((1-h)^3)^{-1}_0\) for its own Hermitian pairing \(h\). The subscript denotes the extension by zero at a pole. Both satisfy the earlier joint conditions in `hr_gap`, including the thermal criterion and growing histories. The embedding carries the unit, incidence and both tables.

* **A scalar common to the two fields.** Both contain \(2\). In \(F_0\) neither \(2\) nor \(-2\) occurs as an interior reciprocal reading, even allowing arbitrary pairs of points. In \(F_1\) both occur on the interior of one axis. The [sign result](ReturnBallSigns.lean#L59) explains why. For magnitudes above one, the two signs occur together. The positive value is attainable on the diagonal, and the negative one requires distinct points.
* **A reading outside the smaller field.** Take \(x=\sqrt[3]{2}>0\) and \(v=(1+x)^3\). This [single reading](ReturnBallNew.lean#L49) occurs on both diagonals in the larger plane. Since \(v\ne0\) and [\(vx=v+3\)](ReturnBallRecover.lean#L48), [any embedded field containing it](ReturnBallPull.lean#L50) also contains \(x\). The image of the smaller plane misses both \(x\) and \(v\).

Thus the interior reciprocal readings recover the whole scalar line of **their own** solution. The theorem does not make the scalar lines of all solutions identical. Neither of the two examples represents every bounded comparison state. Whether the primitive return requirement forces sufficient additional conditions for the analytic \(\mathrm{CH}^2/\mathrm{CP}^2\) pair remains open. No classification into four families is used.

## Recording and historical statements

[Recording on both tables](ReturnBallRecord.lean#L66) places the six-reading theorem, exclusion of zero, reversal witness, exact image in every admissible frame and the finite recording rules into both tables at arbitrary finite depths. This uses a proof under the solution hypothesis. Recording a proposition does not discharge the hypotheses of its proof.

The [separate search proof](search/README.md) recovers [two historical conclusions](search/Search.lean#L1123) for supported, closed arithmetic formulas with a truth hypothesis. It uses the simultaneous conditions that bounded growing histories have a point with the same upper comparisons and that nonempty radial fixed states agree. A local version replaces the first condition with representation of all nonnegative cuts below one interior bound in an admissible frame. The proof derives the required search principle under these conditions. No further search principle is postulated. Neither version proves the two historical theorems unconditionally. The [historical ledger](ball-history.json) still retains 4,908 of 7,343 entries, with 2,435 unresolved.

## Verification

The [inventory](ball-inventory.md) gives the 65 new theorem statements and five definitions in 22 modules. The [input list](ball-inputs.md) gives the bodies and primitives used in the five definitions. The [dependency audit](ball-audit.json) separates the general results from the two concrete models. The general generation theorem assumes a formal solution and uses its recovered projective operations. The definitions do not import arithmetic on the natural numbers. Parts of the wider proof, including transport to the original labels and finite recording, do use natural numbers.

The [main replay](ball-replay.log) reports empty axiom lists for all 70 roots. A fresh kernel at trust level zero and with zero imports checked 9,504 submitted declarations including 7,253 theorems, plus 102 generated recursors. It rejected a corrupted proof. The recording checks for these 7,253 proofs use the indicated constructed tables or the stated whole-comparison hypothesis. The [search replay](search/search-replay.log) independently checked 8,651 declarations and reports eight axiom-free theorem roots. The two dependency sets overlap. Neither replay uses Mathlib or the three standard Lean axioms. The audit checks the formal statements and their dependencies. It does not prove that the stated solution hypothesis follows from a logically weaker datum.

For an offline check of the saved evidence, sources, predecessor archives and hashes, run

```sh
python3 -B check_ball.py
```

To rerun the Lean proofs on the original independent workspace with its Lean 4.29.1 toolchain and predecessor object files, run

```sh
ulimit -s 65520
python3 -B replay_ball.py
python3 -B search/replay_search.py
```
