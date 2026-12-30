# Why every point has an output

The [previous criterion](REPORT.md) required a particular comparison to have an output at every point. The [new criterion](reach/RHReachCriterion.lean#L20) deletes that requirement. The [forward proof](reach/RHReachInputs.lean#L67) constructs outputs for **every** pair of live parameters on a common direction. This includes the comparisons needed for selecting both tables.

## What changed

Write $P_{ak}(x,u)$ for the [contact path](incidence/RHIncidencePath.lean#L17) taking $x$ to $u$ with parameters $a,k$. A live row has at least one contact. Two rows are disjoint when no column is positive in both.

Given disjoint live rows $k,y$, the old condition asked for $a$ with

1. $P_{ak}(y,a)$,
2. $\forall x\,\exists u\,P_{ak}(x,u)$,
3. whenever $x,z$ share a contact $i$ and have outputs $u,v$, those outputs share a contact $j$ retaining every direction of $i$.

The new condition keeps **1 and 3**. The second statement is now [a conclusion](reach/RHReachBridge.lean#L73). A [source check](audit/test_reach.py) expands the old condition, deletes exactly that conjunct and checks that the whole normalized statement matches after variable renaming. The verifier also checks the Lean expressions and their transitive dependencies.

The stipulated output $y\mapsto a$ is still an existence requirement. The boxed law recognizes a point by its own reading. By itself it supplies no such step. The [other eight clauses](reach/RHReachCriterion.lean#L20) remain visible. They concern the two diagonal tests, symmetry, the boxed law, positive or blank readings, exchange at the unit, common readings, and equality of the two orders of cross reading.

## How the proof works

**1. Transfer a contact.** Suppose two live rows have identical sets of directions. The prescribed first step can be [applied again at its endpoint](reach/RHReachTransport.lean#L22) using the shared comparisons already in that step. Apply condition 3 with the two inputs equal. This carries a positive test forward. Transport it back in the other order. The initial and final tests meet at the original row, which forces them to agree as rows. Thus the sets of directions agree exactly.

Reading the two shared contacts of the first step backwards now [proves equality of directions](reach/RHReachTransport.lean#L87) for any two live points lying on the same direction. This gives [projection onto any direction meeting the reference](reach/RHReachReading.lean#L57). No motion, coverage theorem or selected solution has entered.

**2. Use the diagonal.** If one direction had only a single live row up to equality, that property would propagate through each contact. A common contact with the point missing its diagonal would then force a self-contact. In the absence of a common contact, the two points already lie on the same direction and the contradiction is immediate. This [rules out singleton live directions](reach/RHReachPin.lean#L35). It also [pins down the unit row](reach/RHReachPin.lean#L56) whenever another row contains all its contacts.

**3. Use both orders of comparison.** Let $f$ be live and silent on the direction of the marked unit $e$. A row contacting $e$ and silent at $f$ has [the same row as the unit](reach/RHReachUnit.lean#L21). At a joint contact $d$ the two readings give a [witness for the inverse at the blank](reach/RHReachUnit.lean#L86).

Suppose a live $x$ were silent at both $e$ and $f$. A contact shared with $e$ would let the two blank inputs return the unit. Composing with the inverse in the two orders would identify the blank with the unit. The [contradiction](reach/RHReachSilence.lean#L24) uses the auxiliary contacts only inside a proof of falsehood. It never extracts witnesses from double negation. This proves a [perpendicularity statement](reach/RHReachSilence.lean#L68) before constructing a perpendicular motion.

**4. Connect two inputs.** At a common reading of a live point on the unit direction and any other live point, a positive result supplies an actual shared contact. A silent result [puts both on the unit direction](reach/RHReachSilence.lean#L93). A live reference silent at the unit can then be used as an intermediate point.

Consequently [every pair of live rows](reach/RHReachBridge.lean#L33) $a,x$ admits $z,i,j$ with

$$
Q(a,i)\ \land\ Q(z,i)\ \land\ Q(z,j)\ \land\ Q(x,j).
$$

[Transfer each contact](reach/RHReachBridge.lean#L62) in succession. This constructs the output for $x$. A blank maps to itself. The argument [recovers the old requirement](reach/RHReachBridge.lean#L93) without using exchange at the unit. Exchange is still used later for selection.

## Where closure enters

[The three motion properties](reach/RHReachInputs.lean#L97) now follow after coverage. The agreement statement has the same scope as before. It compares $x$ to $a\in A_e$ at $k$ with $Q(k,e)$.

[The normalized equivalence](reach/RHReachCriterion.lean#L20) proves necessity and sufficiency. For either presentation, [the marked criterion](reach/RHReachCriterion.lean#L64) also checks the sign and the naming of equal rows on the axis. It is [equivalent to the archived datum after quantifying the mark](reach/RHReachCriterion.lean#L88). [Selection](reach/RHReachClosure.lean#L52) constructs the graphs and their arithmetic. The [reverse proof](reach/RHReachClosure.lean#L19) recovers the shorter tests on the partner's contacts by membership. The [existence theorem](reach/RHReachClosure.lean#L117) has no field premise.

These results do not establish that the equation $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ for an unspecified evaluation forces those tests.

## A sharp finite check of the remaining local requirement

Take the six rows below. Use $0$ as the blank and $1$ as the unit. Entries list all positive columns.

| Row | Table A | Table B |
|---|---|---|
| 0 | $\varnothing$ | $\varnothing$ |
| 1 | $1,2,3$ | $1,2,3$ |
| 2 | $1,2,4$ | $1,2,4$ |
| 3 | $1,3,5$ | $1,5$ |
| 4 | $2,5$ | $2,5$ |
| 5 | $3,4$ | $3,4$ |

Both satisfy all eight other clauses. In A the ordered pairs $(4,5)$ and $(5,4)$ are disjoint. In B there are four such pairs. For each pair, **no** choice of $a$ satisfies even $P_{ak}(y,a)$. The common-contact chain of step 4 exists for every pair of live rows in these tables, so connectedness alone cannot replace the local step.

The [Python regression](audit/test_reach_examples.py) exhausts symmetric tables through six points after naming the blank and unit. The [blank theorem](report/RHReportBoundary.lean#L77) justifies fixing $0$, and $Q(e,e)$ distinguishes it from the unit. Among 549 labeled tables on two through five points none satisfy the other eight clauses. On six points, 36 of 16,384 do, all failing the first step. Permutations fixing the two names give exactly the two forms above. This finite computation is separate from the kernel replay. The tables test this particular list of clauses. They carry no prescribed external geometric interpretation.

## Additional membership results

[The same pair](reach/RHReachJoint.lean#L21) supplies three further internal calculations.

* [The scalar response label](reach/RHReachBand.lean#L21) is uniquely $n(n+2)$ in degree $n$. The two increments use the recovered unit.
* [Reflection of a scalar grid cell](reach/RHReachBand.lean#L43) reverses its central weight. After opposite signed compensations, the two weights pass the same test for triviality on sixth roots, equivalent to divisibility by the internal six.
* [The centered three-point matrix](reach/RHReachGram.lean#L23) has three principal minors of order two whose sum is $-(a+b+c)$, and a determinant equal to the sum $r+r^*$ of the two oriented products. The characteristic in centered coordinate $h$ is $h^3-h(a+b+c)-(r+r^*)$.

The [comparisons](verification/reach/comparisons.tsv) to manuscript assertions 172, 175, 189 and 229 are partial. The Lean results concern the scalar grid and three-point packets. General representation-theoretic identification and arbitrary matrix size remain outside these comparisons. [179 of 198 named assertions](verification/reach/claims.tsv) now have an internal comparison of some kind. Nineteen have none.

## Verification

The [input inventory](verification/reach/criterion.tsv) lists six definitions in the normalized hypothesis and ten in the marked one. No user definition was added. All 46 [new theorems](verification/reach/inventory.tsv) have empty axiom reports. [The audit](verification/reach/totals.json) replays 15,580 declarations including 12,399 theorem statements in an empty kernel. It rejects a deliberately corrupted proof and checks that the construction of the outputs is independent of the earlier coverage condition, the frame, and selection.

From the package root run

```sh
python3 -B audit/check_reach.py --inventory
python3 -B audit/test_reach.py
python3 -B audit/test_reach_examples.py
```

Omit `--inventory` for a single-worker Lean replay under the 9,536 MiB resident memory guard.
