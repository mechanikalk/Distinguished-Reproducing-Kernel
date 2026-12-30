# Recovering the kernel by comparing points

Fix a type $X$ and a binary relation $Q$. The [equivalence at a fixed mark](incidence/RHIncidenceDatum.lean#L21) and the [unmarked equivalence](incidence/RHIncidenceDatum.lean#L57) give an alternative to the archived Lean input `Concise.ContactInput.datum` in `Datum.lean` (included in `base.zip` in the standalone package). Every quantified object in the new test is a point of $X$. The test can refer to every point, including on an infinite carrier.

The [selection theorem](incidence/RHIncidenceClosure.lean#L36) derives the original solution with explicitly computed tables. The proof can use the earlier geometric results. The input formulas and the formulas computing the entries have a separate syntax check.

## What happened to the frame and the motion?

The [archived frame](MOTION-RECOVERY.md) records a reference point, an origin, a shift between them, a second direction and a turn. It also includes conditions ensuring the readings account for every point. A motion in that definition relates inputs and outputs in the same directions. Every input has an output and every output has a preimage. Two motions can act on the two slots of a contact.

The previous proof recovered a frame but still tested cells against all suitable motions. The [new comparison](incidence/RHIncidenceTests.lean#L25) checks possible destinations of one reference point. Once a destination is fixed, shared contacts determine the other output rows. The [recovery theorem](incidence/RHIncidenceCriterion.lean#L66) proves that the point tests give the original comparisons and a perpendicular motion. No particular motion has to be chosen.

## How a point determines a change

Write $x\sim y$ for equality of contact rows. Use [the directions and agreements of (4) and (5)](Directions.lean#L8). Suppose a change carries $e$ to $a$. How could one find its value at $x$?

If $e$ and $x$ both contact $t$, look for a test $s\in A_t$ contacted by $a$. The answer $u$ must belong to $A_x$ and contact $s$. Two names in the same direction that share a contact have identical rows. Applying this observation first to the test and then to the answer [forces the output row](incidence/RHIncidencePin.lean#L22).

When $e$ and $x$ have no common contact, an intermediate point suffices. The [coverage proof](incidence/RHIncidenceCoverage.lean#L21) obtains a path of length at most two to every live point in a solution. A blank has no contacts and goes to a blank. This gives [ContactPath](incidence/RHIncidencePath.lean#L17). Repeated names are allowed.

The converse matters. Before assuming a solution, suppose $Q$ is symmetric, $Q(e,e)$, and the reference direction passes the following test.

* A pair of candidate images $a,b$ must cover every point in both directions and preserve every contact and noncontact when used in the two slots. [PathReturn](incidence/RHIncidenceTests.lean#L12) checks these requirements on the explicit paths.
* Repeating the first path from $e$ through $a$ must produce every nonblank name of $A_e$. The reverse inclusion is [automatic](incidence/RHIncidenceAxis.lean#L50).

Then [every eligible image of the reference extends](incidence/RHIncidenceMatch.lean#L40) to a pair returning the entire contact table. [Testing equality of cells](incidence/RHIncidenceMatch.lean#L67) by paths is equivalent to testing with every paired change. The proof uses neither a frame nor a chosen perpendicular motion.

## Which conditions still have to hold?

On the presentation with a diagonal contact, the [exact criterion](incidence/RHIncidenceCriterion.lean#L32) requires the following together.

1. The boxed point law $x\sim k\iff x\in A_k\land x\equiv_k k$, symmetry, and $Q(e,e)$.
2. Direction recovery at $e$ and at some $f$ with $Q(f,f)$, using the same path formula at each.
3. Every point has an answer to both the [local step](RHLocalUnit.lean#L53) and the [perpendicular comparison](incidence/RHIncidenceTests.lean#L30) at these marks.
4. For $Q(k,e)$ and $a\in A_e$, if $x\equiv_k a$, every local output of $x$ agrees in direction $k$ with every local output of $a$.

The old blank-reflection test on the second direction [follows from the two direction tests and availability](incidence/RHIncidenceBlank.lean#L57). In particular its proof uses neither item 4 nor point recognition. The [four-coordinate obstruction](RHSelfFour.lean#L109) explains why item 4 deserves attention. Two outputs of the blank can be distinguished in a direction contacting $e$.

For the literal archived input, identify equal rows on the normalized reference axis by equal names. If the original mark has no diagonal contact, change to the [opposite column](incidence/RHIncidenceLevel.lean) and require that changing back return every original entry. The [level proof](incidence/RHIncidenceOpposite.lean) justifies this for either presentation. The marked equivalence keeps $e$ fixed and makes no claim that all marks coincide.

## Arithmetic and the cubic

[Multiplication](incidence/RHIncidenceValue.lean#L74) by a live scalar $a$ reads the path carrying $e$ to $a$. Multiplication by zero returns a blank. The same test acts on vectors.

[Addition](incidence/RHIncidenceOperations.lean#L23) uses a perpendicular $f$ and the unique row $d$ with the readings of $e$ and $f$ in their respective directions. To test $x+y=z$, compare each triple $(x,y,z)$ against any point $t$. There must be a single point $r$ reproducing all three comparisons against $(e,f,d)$. In the pairing recovered by the proof the equalities are
$$
\langle x,t\rangle=\langle e,r\rangle,\qquad
\langle y,t\rangle=\langle f,r\rangle,\qquad
\langle z,t\rangle=\langle d,r\rangle.
$$
The [proof in both directions](incidence/RHIncidenceSum.lean#L51) shows agreement with the previously recovered sum on the entire carrier. The existence of suitable $f,d$ is proved for genuine sums. The test does not require the caller to choose them.

The [entry formulas](incidence/RHIncidenceCubic.lean) apply the same cubic to a reading and its opposite. In scalar notation their common equation is $a=b(1+r)^3$. The partner uses the inverse at the opposite reading and the blank at its pole. [Every accepted pair](incidence/RHIncidenceEquation.lean#L45) agrees entry by entry with these formulas. [Reading from either face again](incidence/RHIncidenceClosure.lean#L21) returns both entire tables.

## Scope and verification

The equivalence eliminates quantification over unknown relations and functions in the input. It preserves substantive requirements about coverage and consistency. Derivation of those requirements from the shorter philosophical principle remains open. The [existence proof](incidence/RHIncidenceClosure.lean#L71) provides one model. Recording a proposition in this solution by the membership rule uses its proof.

The empty-kernel replay checked 14,883 declarations, including 11,786 theorems. The point comparison work adds 43 theorems. The [regression tests](audit/test_incidence.py) check that the inventory detects extra proof inputs, hidden dependencies and missing entries.

The five formula modules introduce 14 definitions. They import only [Directions](Directions.lean) and each other. The local step uses two existing definitions, and direction, agreement and row equality use three. The [syntax checker](audit/PointSyntax.lean.inc) inspects all 19 bodies, three equivalence statements on the input side and the premise of the selection theorem. It rejects the older unrestricted motion comparison as a control. This check concerns the formulas. The equivalence proofs refer to the historical predicates.

From this directory, run [the audit](audit/check_incidence.py) with `python3 -B audit/check_incidence.py` to replay the kernel and the syntax check. Use `--inventory` to check the saved [proof inputs](verification/incidence/inventory.tsv) and [totals](verification/incidence/totals.json) without starting Lean.
