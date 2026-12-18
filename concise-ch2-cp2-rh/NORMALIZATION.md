# What the comparison recovers

The [main equivalence](normalize/RHNormalizeCriterion.lean#L60) concerns a binary contact relation $Q$. A point is live if its row has a contact. Write $x\sim k$ for equality of the two rows. Use the original [definitions (4) and (5)](Directions.lean)

$$
x\in A_k \iff (x\sim k)\ \lor\ \neg\exists t\, (Q(k,t)\land Q(x,t)),
\qquad
x\equiv_k y \iff \forall t\in A_k,\; Q(x,t)\leftrightarrow Q(y,t).
$$

## What happened to the frame and motion?

The [archived definition](MOTION-RECOVERY.md) asks for a way to read the whole table from one marked row. Its requirements include the following.

* A **frame** locates an origin and two reference directions. Its shift takes the origin to the unit and preserves agreement in every live direction. The second mark has no contact on the first axis. A turn takes the second mark to the unit, preserves and reflects contact, and preserves readings in the marked row. The frame also has tests for distinguishing names on the first axis and detecting the shifted outputs.
* A **motion** in the archived terminology relates every input to an output, reaches every output and keeps each point in its original directions. A pair of motions carries contacts forward when acting on the two slots of the table. Whenever the same motion works in both slots, the marked row must retain every reading. The turn can exchange directions.

The [new proof](normalize/RHNormalizeClosure.lean#L45) takes no candidate shift, turn or pair of motions. The [point tests](normalize/RHNormalizeCriterion.lean#L20) give the [perpendicular turn](shared/RHSharedMotion.lean#L31) at the same two marks. Its inverse is three forward steps. With the presentation and naming conditions, [frame recovery](shared/RHSharedDatum.lean#L56) gives a unique blank, a shift determined up to equal output rows at the recovered mark, and invariance under all simultaneous motions. The recovered mark can depend on the presentation.

The question left is why the point comparisons work everywhere. The examples below locate four places where this can fail.

## One rule independent of the marks

The [normalization rule](normalize/RHNormalizePath.lean#L23) has no chosen unit, second direction, origin or transformation. For each live $k$ and each live $x\in A_k$ it asks for

$$
\exists a,v,\qquad
v\in A_a,\quad Q(k,v),\quad
\operatorname{KeepsShared}(a,v),\quad C_{a,v}(x,a).
$$

Here $C_{a,v}$ compares points using $a$ as reference and $v$ as its proposed image. The [path formula](incidence/RHIncidencePath.lean) checks that the two points belong to the same directions. It pairs two blanks or uses two shared contacts. At each contact the test and its image are in the same direction. The [consistency condition](shared/RHSharedTests.lean) requires an output at every point. When two inputs contact a common test, their outputs must contact a common test retaining each direction of the old test.

This is a replacement hypothesis whose equivalence is proved in the presence of the remaining local conditions. It concerns every pair of live points in one direction. The comparison must stay in its own direction, $v\in A_a$. The target $v$ must contact $k$. Its membership in $A_k$ is derived.

## What follows before geometry

1. **Second application.** The rule specifies $x\mapsto a$. Read the two shared contacts backwards. At each link, two tests in the same direction sharing a contact must have the same row by (4). This [forces](normalize/RHNormalizePath.lean#L48) $a\mapsto v$ under the same comparison. Both applications preserve membership of every direction, so $x\in A_k$ implies $a\in A_k$ and then $v\in A_k$.
2. **Unique target row.** First take $x=k$. Then $k$ and $v$ have exactly the same directions. Any other $w\in A_k$ contacting $k$ must lie in $A_v$. Since both share $k$, [their rows agree](normalize/RHNormalizeDirection.lean#L20). This [identifies the target](normalize/RHNormalizeDirection.lean#L33) for every live $x\in A_k$ and proves that $k$ and $x$ have the same directions.
3. **Recognition.** If $x\in A_k$ agrees with $k$ there, an intrinsic contact of $k$ would also contact $x$. For a live $k$ this forces $x\sim k$ by (4). For a blank $k$ we have $A_k=X$. Hence the [boxed point law](normalize/RHNormalizeDirection.lean#L55) and [exact point return](normalize/RHNormalizeDirection.lean#L68) hold for all names.
4. **Every self-contact.** If $Q(e,e)$ then $e$ is its own target up to row equality. Normalizing $e$ against itself exchanges two marks. The square fixes every row and [gives coverage](normalize/RHNormalizeRebase.lean#L30). Reading the comparison from $e$ now gives the [two-step unit test](normalize/RHNormalizeAxis.lean#L20). Applying it at a second self-contact and transporting the witnesses back to $e$ gives [visibility](normalize/RHNormalizeAxis.lean#L40).

The [test at the unit](normalize/RHNormalizeAxis.lean#L20) follows before the construction of any paired motion. The proof of visibility then uses the recovered pairs. These arguments use symmetry and the displayed rule, with self-contacts specified where relevant. The [converse](normalize/RHNormalizeSquare.lean#L74) uses the solution. Projecting a contact of $k$ gives its target. A paired change carries $x$ to this target. The unit test provides a square root of that change at $e$, and propagation across shared contacts identifies its square on every row. The intermediate point is the required $a$.

## The remaining local conditions

For the normalized selection theorem we still need symmetry, two self-contact marks $e,f$, and the unmarked rule. At the same pair of marks we need

* A [unit step](RHLocalUnit.lean#L53) at every point.
* A [perpendicular output](incidence/RHIncidenceTests.lean#L30) at every point.
* For $Q(k,e)$, $a\in A_e$ and $x\equiv_k a$, every step output at $x$ must agree in direction $k$ with every step output at $a$.

The [forward proof](normalize/RHNormalizeCriterion.lean#L20) recovers the former point tests before the frame and motion are constructed. The [archived presentation](normalize/RHNormalizeCriterion.lean#L81) also fixes the sign convention and the names on the marked axis. The [selection theorem](normalize/RHNormalizeClosure.lean#L45) gives the accepted tables, arithmetic and polynomial results. The [membership proof](normalize/RHNormalizeClosure.lean#L22) recovers the conditions on the link relation of the partner. The [model](normalize/RHNormalizeClosure.lean#L93) separately establishes existence.

### Three tests of necessity

Each example satisfies the unmarked rule, exact point return and the other two local conditions at the indicated marks. None admits a solution at any mark.

| Local condition omitted | Table | Failure |
|---|---|---|
| [Step exists](normalize/RHNormalizeTwo.lean#L21) | A blank and one live point, with the two marks equal | The live point steps to itself. The blank has no step. |
| [Perpendicular output exists](normalize/RHNormalizeFour.lean#L20) | The four subsets of two labels, with contact by nonempty intersection and singleton marks | The blank and both marks have perpendicular outputs. The union has none. |
| [Agreement is preserved](normalize/RHNormalizeFive.lean#L21) | A blank and four live points in two opposite pairs. Live points contact every live point except their opposite. The marks are one opposite pair. | The unit steps to itself and to the blank. These outputs disagree on the unit. |

In the last example both [conflicting diagrams](normalize/RHNormalizeTurn.lean#L44) use the same corner. Excluding arbitrary choices of corner would leave the conflict intact. In the two-point example the marks coincide, which the current input allows. The examples show which conditions cannot simply be deleted from this criterion. A different formalization of evaluating the entire state could impose more constraints. Deriving the rule and the local conditions from bare equality of the before and after kernels remains open.

### What the four-cycle can settle

Take the [nine points](RHNineBase.lean) of $\mathbb F_3^2$, with $Q(x,y)$ meaning $x\cdot y=1$, $e=(1,0)$ and $f=(0,1)$. The [joint theorem](normalize/RHNormalizeNine.lean#L61) verifies all three local conditions and exact point return. The [step](normalize/RHNormalizeGrid.lean#L69) is exactly $x\mapsto e+x$. A [perpendicular output](normalize/RHNormalizeGrid.lean#L22) is $R^3x$, where $R(x,y)=(-y,x)$.

The same example recovers both finite tables entry by entry from either one. The turn preserves both tables and has period four on every nonzero point. For the same anisotropic pairing, [$R$ is skew-adjoint and $R^2$ is self-adjoint](normalize/RHNormalizeNine.lean#L45).

**Why does the comparison still fail?** Starting at $-e$, the turn works in two steps, $-e\mapsto -f\mapsto e$. It leaves the direction of $e$ to do so. The comparison required by the rule has to stay in that direction. After taking $e$ as the reference, [every such comparison acts by a single sign](normalize/RHNormalizeSign.lean#L23). Both signs square to the identity. Consequently the second application fixes $-e$ and [cannot reach $e$](normalize/RHNormalizeSign.lean#L51).

This is a test of the stated finite recovery operations. Whether they capture everything required of evaluation of the whole state is a separate question.

## Verification

The 15 modules add 42 theorems and one written definition, `Normalizes`. Lean generated eight additional definitions for pattern matching. The [joint replay](verification/normalize/totals.json) checks 15,117 declarations including 11,981 theorem statements in an initially empty Lean kernel. The replayed dependencies contain no axiom declarations or Mathlib imports. The [inventory](verification/normalize/inventory.tsv) lists the proof inputs for each theorem. The [audit](audit/check_normalize.py) checks the point formulas, the order of dependence and the preservation of the earlier proof register. It separately checks that the proof at $-e$ does not infer the failure of normalization from the failure of the archived frame.

Run `python3 -B audit/check_normalize.py --inventory` to check the saved evidence or omit `--inventory` for a serial Lean replay. Run `python3 -B audit/test_normalize.py` to check for hidden dependencies and enumerate all four examples independently.

A proof with an empty axiom list can still use hypotheses. In particular, the existence theorem constructs one model, and the selection theorem applies to every relation that meets its stated conditions. Recovering these conditions inside a solution proves the converse. The implication from equality alone remains open.
