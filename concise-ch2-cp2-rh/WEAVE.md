# Which part of the return produces a square root?

## Where the movement entered the proof

The [December 17 comparison theorem](recovery/RHRecoveryTests.lean#L65) is an equivalence. Its right side already says something about motion. Set $y=x$ in the shift law. A point agrees with itself in every direction, so the law requires an output at that point. It also requires agreement of the outputs of agreeing inputs. Set $k=x$ in the next law. That requires a perpendicular test output. Applying the theorem to a solution recovers the laws. Applying it in the opposite direction needs proofs of those laws.

The [new motion proof](weave/RHWeaveInputs.lean#L118) starts from nine tests on points of the table. It constructs a second mark $f$ with $Q(f,f)$, a displacement and a perpendicular output at every point. Agreement of $x$ with $a\in A_e$ at $k$ with $Q(k,e)$ passes to their displaced outputs. The [marked selection theorem](weave/RHWeaveClosure.lean#L54) recovers the frame with the full shift law. It retains the presentation and naming checks.

**The question about the short datum remains.** What forces the point tests from evaluation in the same unit? The [four-coordinate example](recovery/RHRecoveryBoundary.lean#L64) in Lean satisfies recognition, cell return, comparison preservation under the stated paired tests, a four-cycle and a perpendicular motion together. Its local laws still fail as a package. This limits that specific formulation of invariance. A more restrictive description of evaluation would have to account for the difference.

## Multiplication comes before the square condition

A row is live if it has a contact. Write $P_{a,b}(x,u)$ for the [two-contact path](incidence/RHIncidencePath.lean#L17) from $x$ to $u$ with parameters $a,b$. Directions and agreement use [equations (4) and (5)](Directions.lean). The [normalized criterion](weave/RHWeaveCriterion.lean#L22) keeps clauses 1–5, 8 and 9 of the [previous list](PIVOT.md). Those seven tests are nontriviality, symmetry, recognition, reading a direction or agreeing with a blank, transfer of a column, common reading and the two orders of intersection reading.

Two clauses change together.

* **Exchange.** Take $a,b\in A_e$. Suppose $P_{e,a}(x,u)$ and $P_{e,b}(u,e)$. If $P_{e,b}(x,w)$, $P_{e,a}(y,v)$ and $P_{y,v}(w,z)$, require $Q(z,e)$. This tests the reversed order even when the second comparison is made using an intermediate pair $y,v$.
* **Middle point.** For every live $y$ sharing no contact with $e$, require some $a$ with $P_{a,e}(y,a)$. There is no output uniqueness clause in this test.

The seven unchanged tests and exchange are the **eight tests** below. The [forward](weave/RHWeaveInputs.lean#L22) and [reverse](weave/RHWeaveInputs.lean#L67) proofs establish equivalence of the two complete lists. Exchanging through an intermediate pair carries information. With the previous eight tests, it is [equivalent](weave/RHWeaveOrder.lean#L83) to uniqueness up to equal rows of every $P_{e,a}$ output for live $a\in A_e$, on **all** inputs. Whether the earlier eight alone force this uniqueness remains open. They already [force commutation](weave/RHWeaveOrder.lean#L57) of existing paired changes and row uniqueness for live inputs on the unit direction.

1. Under the eight tests, [each aligned live pair](weave/RHWeaveOrder.lean#L111) yields a comparison and a companion acting onto the entire table. Together they preserve and reflect contacts. Each output is determined up to equality of rows.
2. Write $ax=u$ for the [existing path product](incidence/RHIncidenceOperations.lean#L16). A blank multiplier gives a blank output. A live multiplier uses $P_{e,a}(e,a)$ and $P_{e,a}(x,u)$. [Lean proves](weave/RHWeaveAlgebra.lean#L83) totality for $a\in A_e$, compatibility with equality of rows, closure on $A_e$, identity, absorption of a blank, commutativity on $A_e$ and associativity of the action. Every live $a\in A_e$ has a $b\in A_e$ with $ab=ba=e$ and $ax=u\iff bu=x$ for **every** input and output.
3. Transposing both slots turns $P_{a,e}(y,a)$ into $P_{e,a}(a,y)$. The blank and the unit already have roots. Hence the [middle-point test](weave/RHWeaveAlgebra.lean#L133) is exactly surjectivity of squaring on $A_e$.

The [resulting equivalence](weave/RHWeaveCriterion.lean#L114), conditional on the eight tests, is

$$
\left(Q(e,e)\ \land\ \exists K,L\ \mathrm{rax\_solution}(Q,e,K,L)\right)
\quad\Longleftrightarrow\quad
\forall y\in A_e\ \exists a\quad a^2=y .
$$

Here the right side is the relational product above. No field, square-root function or choice of sign occurs in that statement. This concerns normalized selection. The [archived input](weave/RHWeaveCriterion.lean#L90) also addresses the two presentations and naming. [Existence](weave/RHWeaveClosure.lean#L119) and [recovery on the partner](weave/RHWeaveClosure.lean#L21) remain separate from forcing a condition on every input.

## Two finite checks of the unit

These are exhaustive [Python evaluations](audit/test_weave_examples.py) outside Lean. Both use $Q(x,y)$ exactly when $B(x,y)=1$. Both pass all eight tests.

| Table | What works | Where it stops |
|---|---|---|
| $B((r,t),(v,w))=rv+tw$ modulo 3 | With $e=(1,0)$ and $f=(0,1)$ the shift is $(r+1,t)$ and the turn is $(t,-r)$. Every directional agreement is preserved. | The only nonzero square is $1$. The row $-e$ has no square root. |
| $B((r,t),(v,w))=rv+2tw$ modulo 5 | At $e=(1,0)$ the row $-e$ has two roots. The eight tests include 384 actual exchange routes and 10,500 comparisons in the two orders of reading. | Neither $2e$ nor $3e$ has a root. For each of the six marks $f$ satisfying $Q(f,f)$, the input $(0,1)$ has no perpendicular output under the path test. |

The second example isolates the scale issue. Relax the unit condition on $f$ and take $f=(0,s)$ with $s\ne0$. All shifts and turns exist, and agreement is preserved. The turn and its effect on the comparison are

$$
T_s(r,t)=\left(t/s,-r/(2s)\right),\qquad
B(T_s x,T_s y)=B(x,y)/(2s^2).
$$

The factor can never be $1$ because the nonzero squares modulo five are $1,4$. Changing the first mark cannot remedy this. For every unit $(a,b)$ the map $(r,t)\mapsto(ar-2bt,br+at)$ takes $e$ to $(a,b)$ and preserves every entry of $B$. Thus a common unit genuinely constrains this example. The first example shows why a quarter-turn in the common unit alone cannot supply all the roots.

## Verification and scope

The [proof inventory](verification/weave/inventory.tsv) lists 53 new theorems. Each gave an empty axiom list. There are no new mathematical definitions or Mathlib imports. Lean generated two match helpers. The [input inventory](verification/weave/criterion.tsv) expands the six definitions in the normalized hypothesis and the ten in the marked one. The dependency check excludes the earlier square step and the recovered frame from the construction of multiplication.

The [replay](verification/weave/totals.json) checked 15,711 declarations in an empty kernel with 89 generated recursors. It covers 12,524 theorem statements and rejected a corrupted existence proof and an incorrect inventory translation. An empty axiom list concerns dependencies of a proof. The hypotheses appearing in the statement still matter. The [historical inventory](verification/weave/claims.tsv) retains 182 of 198 assertions with an internal comparison, including partial comparisons. Sixteen remain unmapped.

Run the saved checks from the package root.

~~~sh
python3 -B audit/check_weave.py --inventory
python3 -B audit/test_weave.py
python3 -B audit/test_weave_examples.py
~~~

Omit the inventory flag for a fresh replay. The checker runs one Lean process at a time with a 9,536 MiB resident memory stop.
