# Does the full symmetry of Σ force the three geometric requirements?

**No, under the two precise readings tested here.** Lean verifies a six-site state whose full symmetry returns at every step. Every structural relationship can be read from the comparisons. Two rows share a neighbor and no two rows share two neighbors. Yet no choice of marks gives the grid.

The gap is visible in a single row. A symmetry can carry an existing witness to its image. A grid needs a witness with a particular pattern of incidences. That pattern can be absent from the entire state.

## Does reproducing every symmetry force completeness?

The [completeness investigation](completeness/README.md) uses the newer ternary comparison and the same three geometric tests. The countable complex example recovers the full symmetry of the state while a particular construction lacks an endpoint. [One exchange of points](completeness/OneSwap.lean) detects the gap when the reconstructed table is considered on its own. The separate check in that directory covers both implications and distinguishes the constructive results from those using classical logic.

## Can the points themselves emerge as primitive relationships?

[The primitive-point investigation](PRIMITIVE-POINTS.md) proves that a primitive idempotent and an irreducible principal left ideal give equivalent tests in the finite setting. On the paper's compact cubic kernel, even the primitive projections that overlap the origin contain a filled rectangle. [CubicResults.lean](CubicResults.lean) checks the failure against the three requirements. Seven additional identities on readings of sections select exactly the affine evaluation points. [CubicSymmetry.lean](CubicSymmetry.lean) exhibits an algebra symmetry fixing the origin that violates this selection. Deriving the extra identities from the datum is open.

## What if K must generate the whole admissible domain?

The [generated-domain investigation](GENERATED-DOMAIN.md) proves that the tables built from the sections of K are exactly the tables it reproduces from both sides. It checks a return operation that uses only admitted inputs. A new eight-site example also reproduces the Boolean incidence table, yet the formal grid tests allow a filled rectangle. [DomainResults.lean](DomainResults.lean) collects the main counterexample. [ProfileRealization.lean](ProfileRealization.lean) explains what goes wrong if every generated profile must itself be a point.

## What if the rule and measure must also return?

The [joint-return investigation](JOINT-RETURN.md) allows the kernel, the entire binary composition rule and every site mass to vary together. It specifies how the rule acts on itself and derives unit masses from positive exact return. The same four numerical possibilities remain. [JointResults.lean](JointResults.lean) checks the three failures under this stronger test. [JointHistory.lean](JointHistory.lean) checks feedback of the actual outputs at every subsequent step. The report also explains what changes if the intervening comparison is K itself.

## The six sites

Put three sites on each of two sides. A pair of sites can agree in side, in column, in both, or in neither. Those are the primitive comparisons in Σ.

```text
           a    b    c
side A    Aa   Ab   Ac
side B    Ba   Bb   Bc
```

The symmetries permute the two sides and permute the three columns. A single permutation of the columns acts on both sides. Let G denote this full group acting on the sites. The unique nonidentity map that commutes with every member of G takes each site to the opposite side in its own column. Call it j. Applying j twice restores the starting presentation.

## What exact reproduction forces

The earlier integer matrix M fails. Its Aa diagonal entry is 3. The corresponding entry in M² is 9 + 1 + 4 + 4 = 18. The earlier event divided by six after multiplication. That computes a different operation. [Six.lean](Six.lean) now proves `original_fails` and retains the old table solely as a check.

Use a single fixed composition rule throughout. Each intermediate site contributes once, with no factor outside the sum.

$$
(K^2)(x,y)=\sum_{z\in\Sigma} K(x,z) K(z,y),\qquad K^2=K.
$$

[AllRelations.lean](AllRelations.lean) defines `Reproduces` to require a list containing each site exactly once and equality of the resulting square to the entire input function. [Event.lean](Event.lean) uses this same square on the successor. This first calculation fixes counting measure. The [joint calculation](JOINT-RETURN.md) derives it under the additional hypotheses there. Deriving the physical measure or the full joint metric and measure from the datum lies outside this finite test.

### Start with four unknowns

Require a scalar entry to tell exactly which kind of ordered pair it describes. Equal entries must mean that one symmetry takes one ordered pair to the other, and conversely. This is `PairComplete`. It is stronger than equality of the two symmetry groups. In this six-site structure the requirement gives four distinct unknowns.

| Entry | Kind of pair | Example |
| --- | --- | --- |
| a | Same site | Aa, Aa |
| b | Same side only | Aa, Ab |
| c | Same column only | Aa, Ba |
| d | Neither | Aa, Bb |

The first row is therefore (a,b,b,c,d,d). Multiplying this row into the four kinds of columns gives

$$
\begin{aligned}
a^2+2b^2+c^2+2d^2&=a,\\
2ab+b^2+2cd+d^2&=b,\\
2ac+4bd&=c,\\
2ad+2bc+2bd&=d.
\end{aligned}
$$

[Selection.lean](Selection.lean) derives these equations from the unweighted square. The four combinations
\(a+2b+c+2d\), \(a+2b-c-2d\), \(a-b+c-d\) and \(a-b-c+d\)
each satisfy \(u^2=u\). Each is therefore 0 or 1. Of the sixteen possibilities, exactly four distinguish all pair types. Lean proves both directions in `all_solutions` for rational entries.

| a | b | c | d | Zero comparisons | Negative entries per row |
| --- | --- | --- | --- | --- | --- |
| 1/2 | 0 | −1/6 | 1/3 | Same side only | 1 |
| 1/2 | 0 | 1/6 | −1/3 | Same side only | 2 |
| 2/3 | 1/6 | 1/3 | −1/6 | None | 2 |
| 1/3 | −1/6 | −1/3 | 1/6 | None | 3 |

The equation fixes each solution's scale. It leaves a discrete choice. If one also requires a **unique negative entry in every row** to identify the move, `selected` proves that only the first solution works. This extra rule requires its own justification. Its solution happens to equal M/6. The derivation assumes neither the ratios in M nor a free normalization.

### Why every solution fails the geometric test

Use the zero comparison as incidence. For the last two solutions the incidence table is empty. The three requirements together imply a fork, so these fail. The first two give the same incidence Q. Theorem `obstruction_all` covers every solution and every choice of the three marks.

Here is the first solution, used in the moving-state example.

```text
          Aa    Ab    Ac    Ba    Bb    Bc
    Aa   1/2     0     0  −1/6   1/3   1/3
    Ab     0   1/2     0   1/3  −1/6   1/3
    Ac     0     0   1/2   1/3   1/3  −1/6
    Ba  −1/6   1/3   1/3   1/2     0     0
    Bb   1/3  −1/6   1/3     0   1/2     0
    Bc   1/3   1/3  −1/6     0     0   1/2
```

For example, its squared Aa diagonal entry is \(1/4+1/36+1/9+1/9=1/2\), exactly its input value. Lean checks all 36 entries.

* **Fork.** Rows Aa and Ab both meet column Ac.
* **No filled rectangle.** Rows on opposite sides have no common neighbor. Two distinct rows on the same side share just the remaining site. All six incidence rows are different.
* **No grid.** Try e = Aa. The first label of row Ab must agree with Ab at column Aa, so it must meet Aa. Its only possibilities are Ab and Ac. But Ab shares Ac with Aa, and Ac shares Ab with Aa. This disqualifies both labels.

Why does sharing a neighbor disqualify a label? The first axis through e consists of e itself and the sites that have no common neighbor with e. Every row must agree with its first label on this axis, which includes e. Since e does not meet itself, a row meeting e needs a different label meeting e. The argument at Aa works at every site. It uses only the coverage part of the grid test.

In the ordinary graph on sites the incidences form two triangles. In the paper's graph with separate row and column vertices they form two six-cycles. In either picture there is no filled rectangle.

## What Lean checks

[Results.lean](Results.lean) imports the actual `LocalBook.Pressure` predicate through `NativePositiveSolution`. Its theorem `target` is a definitional equality. The examples test exactly these three implications.

| Requirement | What the example supplies | What fails |
| --- | --- | --- |
| 1. A fork implies the grid | Six sites, a fork | Grid coverage fails for every e and f |
| 2. The grid implies no rectangle and the limit tests | Four sites, three distinct marks, all `LeanPencils` tests | There is a filled rectangle |
| 3. No rectangle implies the grid motions, reflection and projection | Six sites, no rectangle | The required motions include the missing grid |

[Four.lean](Four.lean) uses the two signs on each of two perpendicular axes. The matrix is the projection onto the sign differences. Its diagonal entries are 1/2, comparisons of opposite signs on one axis are −1/2, and cross-axis entries vanish. Lean checks its unweighted square. The two signs on one axis meet both signs on the other. Opposite signs give the first two marks, and a vector on the other axis gives the third. This example has repeated incidence rows. There is no empty row, so the clauses conditional on an origin hold vacuously. The grid predicate alone allows this. Failure of the rectangle conclusion suffices to refute requirement 2. This example makes no separate claim about failure of the limit tests.

Theorem `failures` in [Results.lean](Results.lean) records the two counterexamples. Theorem `not_derivable` negates the universal claim even if one may choose the marks after seeing the entire structure. Theorem `simultaneous` collects the two forms of exact return, reproduction and the six-site obstruction in one statement.

## Two readings of “K is the symmetry of all the relationships”

**1. The full group itself.** In [Group.lean](Group.lean) the first output of the event is the group of all relabelings preserving the successor's structural relationships. A state is a presentation of the sites. It has no field containing a kernel. For every admitted presentation s, the new presentation s′ differs from s, and

$$
T(s)=(G(s'),s'),\qquad G(s')=G(s),\qquad T(s')=(G(s),s).
$$

The group is nontrivial. Its action characterizes the move (`motion_from_group`). A rule stated entirely in terms of that action also recovers Q. Two ordered pairs are of the same kind if a single symmetry sends the first pair to the second. Compare distinct x and y when some z makes (x,y), (y,z) and (z,x) all of the same kind. In this example the test picks out exactly the pairs of distinct sites on the same side (`incidence_from_group`). The rule is an explicit choice. The datum does not specify which invariant relation to read as incidence.

**2. A numerical kernel that represents all the relationships.** Write K for the six-by-six matrix above. In [AllRelations.lean](AllRelations.lean) and [PairOrbits.lean](PairOrbits.lean) the following conditions hold together.

* The bijections preserving K are exactly the symmetries of the independently specified primitive relations.
* Two ordered tuples have identical comparison matrices if and only if **one** symmetry carries the whole first tuple to the second. Repeated sites and arbitrary index types, including infinite ones, are allowed.
* Every relation invariant under the full group is therefore a predicate of the comparison matrix of its arguments. This is logical determination. It does not require an algorithm for every predicate.
* The zero set of K is Q. The unique negative entry in each row identifies j. Lean checks K² = K and KKᵀ = K with the same unweighted sum.

[Event.lean](Event.lean) computes the move from the current comparisons and recomputes the first output by summing products over the **successor**. It proves exact return, a predecessor and a successor for every admitted state, and preservation of every invariant relation. It also instantiates the existing `Drk.DRK.ClosureProposal` interface. Its legacy `properlyCarries` field here means that a readout is shared by distinct presentations. The symmetry argument is independent of that field.

The event changes the presentation. The two presentations are isomorphic. If physical change must distinguish isomorphism classes, that is an additional hypothesis. The classification uses the group acting on these specific sites. It assumes rational comparisons and the stated product, and gives no uniqueness theorem for an abstract group alone.

“All” ranges over structural relationships, including those involving references carried along with the points. Requiring every arbitrary unary predicate to be fixed would include “is this particular site” for each site and force the identity (`all_unary_fixes`). [FixedMarks.lean](FixedMarks.lean) separately checks a five-site example where three references are explicitly named and remain fixed. The remaining two sites exchange, the full comparison matrices classify tuples, the ordinary square equals K, and a filled rectangle rules out the three requirements.

## What the symmetry does give us

[Rigidity.lean](Rigidity.lean) proves the equivalence

$$
\text{three requirements}\ \Longleftrightarrow\
\text{local constructions and sparse limit tests}
\ \land\ \text{marked rigidity}.
$$

Marked rigidity means that the identity is the only incidence symmetry fixing e, f and i individually. **Given the local data**, this is equivalent to excluding filled rectangles. Substituting symmetries of K requires that every marked incidence symmetry preserve K as well. Reading Q as the zero set gives the other direction automatically.

The local data already include the grid, diagonal crossing, rise, shear, reflection, projection and sparse limit tests. [NoBox.lean](NoBox.lean) and `Path.rigid_failure` in [Results.lean](Results.lean) show why these hypotheses matter. Even with a unique empty row, distinct rows, marked rigidity, a fork and no rectangle, the grid can fail. This is a separate test of rigidity, with no reproduction claim for that numerical table.

## The missing step in the proposed recovery argument

For the existing list of 17 statements and its specified rules, `recovery_iff` proves that recovering exactly the true statements is equivalent to the three requirements. In the six-site example statement 15, the fork, is true and survives every symmetry. Its only listed recovery rule needs statement 1, the grid, which is false. Theorem `lost_fork` checks the rule list itself. Recovering all the comparisons leaves this rule unsupported.

A smaller next question is suggested by `radial_witness`. For symmetric incidence without loops, **if any row meets e, why must some row meeting e have no common neighbor with e?** This is necessary for grid coverage. The six-site example supplies no such row. Deriving a reason for its existence from the action would be a first step toward requirement 1. That step alone would leave the remaining grid and limit tests open.

## Reproduce the check

Run `python3 -B verify.py` in this directory with Python 3.9 or newer, Elan, Lean 4.29.1 and the compiled `concise-ch2-cp2` checkout. In an extracted source archive, point the checker to that checkout.

```sh
CONCISE_CH2_CP2=/path/to/concise-ch2-cp2 python3 -B verify.py
```

The checker pins the source of `Drk/Papers/DistinguishedReproducingKernel/Closure.lean`, which it locates in the project or the archive. Set `FPL_V2` to override the source root. It checks four checkpoint manifests and the recorded source, artifact and build receipt hashes of 125 module entries. These checkpoints supply `NativePositivePressure.lean` and its supporting results. Existing compiled dependencies are read in place.

In a new temporary directory the checker builds Closure and 35 native modules with warnings treated as errors. It compares 313 axiom reports against [axioms.txt](axioms.txt). Of these, 33 have empty axiom lists.

The ten compact cubic modules additionally require the v2 Lake project and its Mathlib dependencies. Run `python3 -B verify_cubic.py` in this directory. From an extracted archive use the following command.

```sh
CONCISE_CH2_CP2=/path/to/concise-ch2-cp2 FPL_V2=/path/to/v2 python3 -B verify_cubic.py
```

This checker builds the v2 target `Drk.Papers.NoFreeParameters.CompactCubicCoherentSymbols` and uses the same four concise checkpoints. It compiles the ten new modules in a fresh temporary directory and compares 85 reports against [cubic-axioms.txt](cubic-axioms.txt). Both checkers allow only `propext`, `Classical.choice` and `Quot.sound`. The archive includes Closure and the investigation sources. It omits both external project builds.
