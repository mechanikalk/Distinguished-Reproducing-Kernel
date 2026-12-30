# Which premises follow from exact return?

**Existence is closed for a constructed example. The implication for every relation remains conditional.** In fact, the form of exact return tested here admits a second plane on which a necessary geometric property fails.

## The primitive definitions

[Equations (4) and (5)](Directions.lean) apply to any binary relation $Q$. They define the direction $A_k$ and agreement on that direction. They imply that agreement in all directions is precisely equality of rows. They do not restrict which relations can be supplied. The statements below concern what follows if a relation also reproduces its comparisons.

## Reading a comparison without arithmetic

Fix a reference point $e$. A paired test consists of two changes of names, each total, onto and preserving membership in each direction. Acting on opposite inputs together, the two changes preserve and reflect contact.

To compare two cells, apply the same first change to their first arguments, leaving the second arguments in place. Ask whether the resulting contacts agree for every such test. The [reading](RHReadingRaw.lean#L18) $T(x,y,a)$ says that $a$ lies on the reference direction and the cell $(x,y)$ matches $(e,a)$. A nonblank report must have a positive test. A blank means a row with no contacts.

The following results assume symmetry and $Q(e,e)$, which fixes the self-contacting presentation.

* [Reproduction](RHReadingRaw.lean#L34) has a fixed point description. A name $a$ belongs to $A_e$ exactly when some cell reports $u,v$ in the two orders and $(v,u)$ reports $a$.
* [Every pair on the reference direction has a reading](RHReadingAxis.lean#L54). Hence reproduction is equivalent to [coverage of the direction and the earlier return law](RHReadingReturn.lean#L36) applied to $T$ in both slots. These two slots here use one unshifted table. The later cubic faces are separate constructions.
* [Reversing an input pair](RHReadingUnit.lean#L41) acts as an involution on readings. Applying it twice recovers the original row. [Uniqueness](RHReadingUnit.lean#L22) allows distinct names for a single row.

The [whole-table test](RHReadingReturn.lean#L53) asks for each cell to be reproduced by comparing the opposite outputs of one cell. Every matching reference name must return exactly, with at least one actual answer. This is a candidate formulation of exact return. Its [precise additional content](RHReadingReturn.lean#L60) over reproduction is that every cell has a reading.

Then [projection follows](RHReadingUnit.lean#L53) by reading $(e,x)$, and the [unit recovers the whole relation](RHReadingUnit.lean#L62),

$$
Q(x,y)\quad\Longleftrightarrow\quad T(x,y,e).
$$

There is also a weaker route to projection. Under the transverse motion, separation and forward change, [a blank follows](RHReadingBlank.lean#L60) without projection or placement. [One positive test](RHReadingBlank.lean#L19) yields a representative. [Deciding whether that test exists](RHReadingDecide.lean#L63) therefore suffices. Without this decision the constructive result is [pointwise double negation](RHReadingDecide.lean#L53).

## What remains in the general theorem

[The exact criterion](RHReadingGeometry.lean#L30) keeps the geometry visible. In addition to symmetry, the unit loop and whole-table return, the proof needs a common transverse transport, separation by two directions, a forward change preserving agreement and a placement for every point contacting the unit. Placement means that a contact-preserving pair of changes can move the point to a row silent along the transverse direction while retaining the indicated contact. All tests concern the same relation.

Under these conditions the [reading equals the recovered pairing](RHReadingPair.lean#L44), with arguments reversed because the reference occurs first. There is a [detectable difference between the two orders](RHReadingPair.lean#L72) and [the diagonal is blank exactly at a blank input](RHReadingGeometry.lean#L21). Both properties are consequences. The [recording theorem](RHReadingClosure.lean#L24) still takes the geometric tests as input. The [existence theorem](RHReadingClosure.lean#L48) constructs an example satisfying all of them without any proposition inputs.

## Why placement matters

The second plane uses the project's internally constructed scalar type. Its [relation](RHReadingSplitPlane.lean#L18) is

$$
Q(x,y)\quad\Longleftrightarrow\quad x_1 y_1+x_2 y_2=1,\qquad e=(1,0).
$$

It passes [all the directional tests preceding placement](RHReadingSplit.lean#L40), [whole-table return](RHReadingFailure.lean#L27) and [strict growth at every depth](RHReadingSplit.lean#L54) of the earlier unit stages. In this example [the two orders always match](RHReadingFailure.lean#L32). Take $i^2=-1$ and $x=(1,i)$. The unit contact reads $1$ while the diagonal reads $1+i^2=0$. Every scalar multiple of $x$ gives the same zero against $x$. Thus a [live point has no contact on its own line](RHReadingSplit.lean#L17).

Every solution of the earlier geometric problem [has such a contact at every live point](RHReadingSplitMarks.lean#L16). [Changing the reference cannot help](RHReadingSplitMarks.lean#L41). The [joint obstruction](RHReadingFailure.lean#L56) applies to this precise return test even with the other stated conditions. It leaves open whether a further part of the intended reproduction law forces placement. It makes no identification of the internal scalar type with the classical complex numbers.

## Verification

Run `python3 -B audit/check_reading.py` for guarded serial verification. Add `--inventory` to check the [saved declarations](verification/reading/inventory.tsv) and [group totals](verification/reading/totals.json) without invoking Lean.

The 18 additional modules contain 86 theorems and six definitions. The two general definitions describe a reading and the proposed whole-table test. Four definitions belong to the second plane. Each new declaration has an empty Lean axiom list. Replay in an empty environment at trust level zero checked 6,751 declarations and recorded 5,157 complete theorem statements. The checker rejected a deliberately corrupted existence proof. The 15,083 proposition binders include local and repeated hypotheses.

| Independently checked group | Declarations | Theorems |
| --- | ---: | ---: |
| Return on reported labels | 95 | 44 |
| Whole-table criterion | 88 | 38 |
| Unit, projection and uniqueness | 101 | 47 |
| Reversal and the test for a turn | 84 | 38 |
| Blank before projection | 117 | 61 |
| Recovered pairing | 470 | 348 |
| Bilinear plane with exact return | 1,313 | 792 |
| Strict growth on that plane | 1,253 | 743 |

These groups overlap. The early proofs of return, unit recovery and reversal exclude a chart, arithmetic, cubic evaluators and the completed geometry. The comparison with arithmetic and the constructed examples use later results. All proofs rely on Lean's type theory and kernel.
