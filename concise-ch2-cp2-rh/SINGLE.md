# Recovering a comparison between rows from one input at a time

The [normalized criterion](single/RHSingleCriterion.lean#L21) has eight visible clauses. It no longer prescribes either diagonal value. It requires one pair of live rows with no shared contact, so the local comparison is used at least once. The local rule now tests two possible outputs of **one** input. Lean proves the previous rule for **two different** inputs before choosing any mark or using the solution.

## The test

A row is live if it has a contact. Write $x\sim k$ for equality of complete rows, $A_k$ for the points with row equal to $k$ or no shared contact with $k$, and $x\equiv_k y$ for equality of readings restricted to $A_k$. These are [the point definitions](Directions.lean).

For live $k,y$ with no shared contact, find $a$ such that the [path](incidence/RHIncidencePath.lean#L17) with parameters $(a,k)$ sends $y$ to $a$. This is still an existence requirement. For this path, write $x\mapsto u$ for an output at $x$. If $x\mapsto u$ and $x\mapsto v$, test the following for any $D=A_l\cap A_m$.

$$
\left(\nexists j\in D,\ Q(u,j)\land Q(v,j)\right)
\ \Longrightarrow\
\left(\nexists i\in D,\ Q(x,i)\right).
$$

The labels $l,m$ can coincide. The two outputs can also coincide. This is a negative statement about an overlap. It asks for no output at an arbitrary point and names no destination column.

The earlier [two-input condition](reach/RHReachCriterion.lean#L20) required that if $Q(x,i)$ and $Q(z,i)$, then any outputs $u,v$ of $x,z$ respectively share an actual contact $j$ belonging to **every** direction containing $i$. By setting $z=x$ and choosing any two such directions one [immediately obtains the new test](single/RHSingleInputs.lean#L22).

## Why the converse holds

1. **Locate the direction.** [Pull silence back twice](single/RHSingleTransport.lean#L37) along the designated comparison. For live points with identical sets of directions, take one label to be a test at the destination. Its intersection with a second direction now determines whether that second direction contains the test. An occupied column decides the relevant contact, so [stability](single/RHSingleTransport.lean#L22) suffices. Read the two links of the designated path backwards. This proves that [aligned live points determine the same direction](single/RHSingleTransport.lean#L130). The positive-or-blank test now [supplies an actual contact](single/RHSingleTransport.lean#L148).
2. **Identify the output row.** Repeat one direction label. If two outputs of a live input differed as rows, their common direction would preclude any shared contact. The negative test would forbid the original hit. This gives [uniqueness up to equality of rows](single/RHSingleShared.lean#L35).
3. **Connect two inputs.** If the base shares a contact with the first input, extend across that contact and the one shared by the two inputs. [Uniqueness identifies both outputs](single/RHSingleShared.lean#L51). If no shared output test were possible, neither input could meet the base. They would then be on its direction and, since they meet one another, would have equal rows. This [reduces the failure to the one-input case](single/RHSingleShared.lean#L82).
4. **Produce the witness.** Transfer the input column to the first output. Any possible common column in that direction has the same row as this one. Deciding just the second output's contact at this column [proves the positive result](single/RHSingleShared.lean#L119). This avoids extracting an arbitrary existential witness from a double negation.

[The two-input theorem](single/RHSingleShared.lean#L145) uses only symmetry, the positive-or-blank resolution of readings, and the new local condition. Its dependency graph contains 35 theorem statements. It uses neither the boxed recognition law nor cross readings.

## The diagonals

The [unit proof](single/RHSingleUnit.lean#L22) uses the identity path for all six arguments of exchange. That path exists whether the mark was live or blank. Exchange forces $Q(e,e)$.

The two disjoint live rows [force a blank](single/RHSingleUnit.lean#L36) by agreeing at some live reference. They also [rule out a direction with just one live row](single/RHSingleUnit.lean#L48). Equalize the unit with the blank to get a live reference $f$ silent on the unit direction. If $f$ misses itself, we are done. Otherwise a common reading with $e$ gives a joint contact $d$ or an impossible double silence.

Suppose $d$ contacts itself. The [cross reading](diagonal/RHDiagCross.lean#L21) then takes $(e,e)$ to $e$. There is an [inverse input](single/RHSingleUnit.lean#L130) taking $(e,n)$ to the blank $o$. Comparing the two orders at those readings would take $(e,o)$ to $o$, although it already gives $e$ and has a unique output row. Hence [the joint point misses its diagonal](single/RHSingleDiagonal.lean#L71). The proof [exhibits a live witness](single/RHSingleDiagonal.lean#L103). Conversely a live point missing its diagonal [supplies disjoint live rows](single/RHSingleDiagonal.lean#L136) using symmetry, recognition and resolution.

## What remains in the input

| Clause | Required content |
|---|---|
| 1 | Two live rows share no contact. |
| 2 | Contacts are symmetric. |
| 3 | $x\sim k\ \Longleftrightarrow\ x\in A_k\land x\equiv_k k$. |
| 4 | Each reading has a positive hit or agrees there with an actual blank. |
| 5 | For each ordered pair as in clause 1, there is the first step satisfying the one-input test above. |
| 6 | When one order of two paths ends at the mark, any output of the other order contacts the mark. |
| 7 | Any two rows agree at some live reference. |
| 8 | The prescribed two orders of cross reading have the same outputs. |

Clause 6 retains the unit calibration. The number of clauses is a presentation count. No independence of all eight is claimed. The [marked form](single/RHSingleCriterion.lean#L67) still checks which face is presented and requires a single name per equal row on the marked axis. It uses the [original diagonal to normalize the presentation](incidence/RHIncidenceLevel.lean#L16). The derived diagonal assertions concern the normalized table.

The [coverage proof](single/RHSingleInputs.lean#L80) and [motion theorem](single/RHSingleInputs.lean#L106) precede selection. The latter gives unit displacement and perpendicular output everywhere. Agreement preservation compares $x$ with $a\in A_e$ at $k$ satisfying $Q(k,e)$. [Selection](single/RHSingleClosure.lean#L54) recovers the two graphs, arithmetic and the archived frame. [Readback](single/RHSingleClosure.lean#L20) records the shorter conditions on the partner's contacts. [Existence](single/RHSingleClosure.lean#L121) requires no supplied field. Membership records a proved proposition. The implication from exact equality under an unspecified evaluation to all eight tests remains open.

## Why existence and uniqueness of the first step leave a gap

The [finite checks](audit/test_single_examples.py) are Python calculations outside the kernel replay. A useful test starts with a blank 0 and nine points numbered $1+3i+u$, $i,u\in\{0,1,2\}$. Two such points contact when $u+v+ij=0\bmod 3$. Add six vertices numbered 10 through 15. They all contact each other and themselves. Add the following contacts in both directions.

| New vertex | Additional neighbors |
|---|---|
| 10, the mark | none |
| 11 | 1, 4 |
| 12 | 2, 7 |
| 13 | 3, 8 |
| 14 | 5, 9 |
| 15 | 6 |

All rows are distinct. There are 18 ordered pairs of disjoint live rows. Each has exactly one first step, and each resulting path has at most one output per input. All seven other clauses pass, including 3,504 comparisons of cross readings. For $(k,y)=(1,2)$ the unique $a$ is 3. The path takes $1$ to $2$. But $A_{11}=\{0,11\}$, and row 1 contacts 11 while row 2 contacts neither 0 nor 11. The one-input test fails with $l=m=11$. No added vertex has an output for this path.

This separates the current rule from the weaker demand for a first step with unique partial outputs. The [six-point examples](REACH.md) already separate existence of the first step from the other tests. These are tests of the stated relational conditions alone.

## Other propositions on the same selected pair

The [joint theorem](single/RHSingleJoint.lean#L58) records three internal comparisons with manuscript assertions 155–157. For a recovered quarter turn $i$ and a scalar $z=x+iy$ of unit norm, [the two real coordinate matrices](single/RHSinglePhase.lean#L24) of multiplication by $z$ and multiplication after conjugation have columns

$$
\begin{pmatrix}x&-y\\y&x\end{pmatrix},
\qquad
\begin{pmatrix}x&y\\y&-x\end{pmatrix}.
$$

Their minors are respectively $1$ and $-1$. The products of the latter at [every internal count](single/RHSingleParity.lean#L37) are $+1$ exactly at even counts and $-1$ exactly at odd counts. Thus the block signs at ranks three and two are $(-1,+1)$. [Equal determinant rows](single/RHSingleParity.lean#L64) transfer unit norm from a form-preserving carrier to the frame. [Conjugating by a unit scalar](single/RHSingleConjugate.lean#L34) changes the antilinear coefficient to $r(zr)$, still of unit norm.

All three [comparisons](verification/single/comparisons.tsv) are partial. The proof covers the scalar blocks and their products. A real determinant theorem for arbitrary matrices mixing coordinates remains open. Of [198 named assertions](verification/single/claims.tsv), 182 have an internal comparison including partial ones and 16 remain unmapped.

## Check the evidence

The [inventory](verification/single/inventory.tsv) includes 45 new theorems with empty axiom lists and four compiler-generated match helpers. No user definition was added. The [hypotheses](verification/single/criterion.tsv) expand to six point definitions in normalized form and ten in marked form. The [full replay](verification/single/totals.json) checks 15,629 declarations with 12,444 theorem statements in an empty kernel, plus 89 generated recursors. A corrupted proof is rejected.

From the package root run

~~~sh
python3 -B audit/check_single.py --inventory
python3 -B audit/test_single.py
python3 -B audit/test_single_examples.py
~~~

Omit `--inventory` for a fresh replay. The checker runs one Lean worker and stops at 9,536 MiB of resident memory.
