# Which kernels have been selected?

**On a given marked geometry, both formulas are forced. Across different geometries, the current return law admits inequivalent kernels.** [The formula theorem](ReturnCompareSelection.lean#L48) and [the two examples](ReturnCompareRecord.lean#L66) make these claims precise.

## The selection theorem

The hypothesis of `rv_forced` is the marked law `rf_law Q e o`. It includes incidence and motion conditions, an axis condition and the common calibration of a reference pair. The observation rule specifies how to test a response by projections, swapped incidence, collapse at contact and reproduction of the resulting comparisons. The theorem constructs two observable tables. It proves that any other observable pair agrees at every entry. For the recovered pairing \(h\), these are

\[
 K_+(x,y)=(1+h(x,y))^3,\qquad
 K_-(x,y)=\operatorname{inv}_0\big((1-h(x,y))^3\big).
\]

The inverse is genuine away from zero. The zero case uses the empty reading. On a nonzero diagonal point and its opposite, the two power tests allow independent natural exponents \(m,n\). Both tests pass together exactly when \(m=n=3\). The marked law names neither the exponent nor a candidate table. The theorem does not derive all the marked incidence and observation conditions from preservation and growth.

The earlier theorem `dy_pair` applies even before a completeness test. If a correspondence covers both sets of names and preserves every entry of one kernel, it preserves the other kernel, the unit, arithmetic, quadrance and spread. Repeated names of a row are allowed. [The same correspondence preserves the two tests below](ReturnCompareSelection.lean#L71).

Why can there be two examples? The formula tells us how to evaluate any available pair. It leaves room for different sets of available values. In the examples, the question

> Can the compact table output the sum of its unit with itself?

has opposite answers. A correspondence preserving either whole table would preserve the answer. Both examples have the same sharp thermal condition at all represented scales, a unique nonempty radially closed fixed state within each table, and histories that eventually contain every finite batch. These properties coexist with inequivalence of the two pairs.

## A test using one table

Write \(K(x,y,z)\) for an entry with output \(z\). Write \(x\preceq y\) when

\[
\exists a,b,u,v,\quad
K(x,x,a)\land K(y,y,b)\land K(u,u,a)\land K(v,v,b)\land K(u,v,a).
\]

These five entries [compare the recovered squared radii](ReturnCompareRadius.lean#L46). Distinct points can have the same radius. The following [proposed test](ReturnCompareBase.lean#L74) quantifies over relations on the names of the compact table.

1. Start with the output of any constant row. If \(i\) has been reached, take the output of \(K(i,i,\cdot)\) as the next index. Take the least collection closed under these rules. [The indices](ReturnCompareIndex.lean#L49) in a native returning table are in one-to-one correspondence with the natural numbers.
2. Consider every [growing history](ReturnCompareBase.lean#L66) on these indices. Each stage has a greatest radius, keeps all earlier members, and adds a point above all old radii. The entire history must have a common upper bound. There is no finiteness condition on a single stage.
3. For the union \(U\) of the stages, ask for a point \(p\) satisfying

\[
 \forall b,\quad p\preceq b \quad\Longleftrightarrow\quad
                  \forall x\in U,\ x\preceq b.
\]

This asks for equality of the full set of upper comparisons. A point satisfying it represents the least upper bound in radius. It may lie outside the history. The condition is silent about histories without a bound.

[The main equivalence](ReturnCompareLaw.lean#L70) proves that on accepted solutions this condition is exactly unique intersection of all nested halving families in the recovered unit interval. The proof [converts the indices](ReturnCompareClock.lean#L91) to numbered stages. The [greatest radius of a stage](ReturnComparePeaks.lean#L48) is single valued even without choosing a greatest point. Conversely [a strictly increasing sequence of readings](ReturnCompareStages.lean#L51) gives stages consisting of all representatives of all readings so far. [Upper comparisons](ReturnCompareSup.lean#L48) suffice in both directions. The proof then passes to an arbitrary presentation of the solution.

[Conditional classification](ReturnCompareSelection.lean#L82) follows. Given one accepted solution passing the test, another accepted solution passes exactly when its compact kernel corresponds to the first, and exactly when its reciprocal kernel does. This gives **at most one class** of such solutions. The test is an additional property under investigation. We have neither constructed a solution passing it nor identified such a solution with analytic CH²/CP².

## The obstruction in the two examples

[Diagonalization](ReturnCompareDiagonal.lean#L50) takes any numbered sequence of finite batches and builds a growing history bounded by the unit. Each candidate in the batches has a specific failed comparison. Either a member of the history exceeds the candidate, or an upper bound of the history lies strictly below it. The history can depend on the batches.

* If the batches exhaust the points, the resulting history passes every finite batch of lower and upper requests and defeats every point. [This applies](ReturnCompareDiagonal.lean#L79) to the finite states in both constructed examples. The sequence of finite states supplies the candidates. The proof builds a separate bounded history to test them.
* If a native solution passes the proposed test, [a point within the unit bound](ReturnCompareRecord.lean#L50) escapes any such list of finite batches. This rules out exhausting the whole solution by numbered finite stages. Growth alone still makes sense.

## Which simultaneous requests can be satisfied?

* For weak inequalities \(u\preceq x\preceq v\) with at least one upper request, [finite feasibility](ReturnCompareBatch.lean#L82) amounts to every lower bound being below every upper bound. [Realizing all such families](ReturnCompareBatch.lean#L97) is equivalent on a native frame to representing the upper comparisons of all bounded subsets, including the empty subset.
* [For all bounded subsets](ReturnCompareClosed.lean#L48) this is the full least-upper-bound property on the self-adjoint line. [The exact logical cost](ReturnCompareSplit.lean#L57) on accepted solutions is the growing-history test together with weak excluded middle, \(\forall P,\ \neg P\lor\neg\neg P\). Under the growing-history test, [radial fixed-state uniqueness](ReturnCompareSplit.lean#L75) is equivalent to the limited principle of omniscience for decidable searches. Neither principle is assumed.
* For strict comparisons, ask for a positive point below every positive radius up to the unit. [Each finite subrequest has a solution](ReturnCompareStrict.lean#L92). No positive point meets the entire family. An unrestricted rule realizing every finitely feasible request would therefore be inconsistent with the native geometry.

[Recording](ReturnCompareRecord.lean#L82) keeps the selection theorem and the conditional equivalences at every finite depth. Recording a conditional theorem preserves its hypotheses.

## Verification

The [inventory](comparison-inventory.md) gives 51 new theorems and 14 definitions in 18 modules. All 65 declarations report empty axiom lists. The [kernel replay](comparison-replay.log) started in an empty environment at trust level zero. It submitted 9,500 declarations including 7,229 proofs and checked 9,602 declarations with the 102 generated recursors. A corrupted proof was rejected. The [audit](comparison-audit.json) lists signatures and dependencies. Its checks exclude Mathlib, classical choice, propositional extensionality, quotient primitives, opaque declarations and placeholders.

The [growth test](comparison-inputs.md) reaches eight definitions, including the two earlier definitions `ConstantRow` and `Range.Precedes`, and eight logical declarations. It uses no imported arithmetic, Nat, Bool, distinguished point, field or incidence. The proofs of the equivalences do use natural number induction and other previously derived results. The following sets overlap.

| Key | Count | Scope |
| --- | ---: | --- |
| basis | 16 | The bounded growth test on the compact table |
| plain | 27 | The all-subsets, finite feasibility and explicit gap tests |
| direct | 7,312 | The 59 roots independent of the concrete field model namespaces |
| weak | 4,461 | Cubic formulas, indices, strict comparison failure and diagonalization |
| chain | 7,241 | Comparison with halving, radial uniqueness, upper bounds and finite requests |
| readings | 8,176 | Conditional classification by either kernel and the formula theorem |
| operators | 9,233 | The two examples, logical cost and recording |

The dependency checks separate the universal diagonal construction and the formula proof from the proposed completeness conditions and the concrete examples. The [historical inventory](comparison-history.json) retains 4,908 of 7,343 previous statements. The remaining 2,435 are outstanding. The replay concerns the declarations reached here. It does not establish every historical claim or eliminate the rules of Lean itself.

The package includes the [pinned predecessor archive](ReturnHalving.zip). Run the offline source, inventory and archive checks with

~~~sh
python3 -B check_comparison.py
~~~

Fresh elaboration uses Lean 4.29.1 and the compiled predecessors on the [local search path](lean_path.txt). The subsequent kernel replay starts in a new environment with zero imports.

~~~sh
ulimit -s 65520
python3 -B replay_comparison.py
~~~
