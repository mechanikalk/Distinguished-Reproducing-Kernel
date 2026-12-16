# What the historical rules imply about logic

**The full historical family forces excluded middle.** [The proof](Lift.lean#L50) uses the universe instances already present in `historical`. It needs neither an extra specialization nor a geometric witness. This is a conditional necessity result. Whether the datum supplies the historical family remains open.

## Why two rules suffice

For any proposition `P`, let `D P` mean `∀ _ : PLift P, P`. The type `PLift P` wraps a proof as an ordinary element. The proposition `D P` always has a proof, since any input carries a proof of `P`.

1. [A single instance](Lift.lean#L10) of the nonempty constant quantifier rule `raw15` gives `P → (D P = P)`.
2. A previous result shows that the division biconditional, historical counterpart 120, forces stability of equality. [The particular stability needed](Lift.lean#L17) says that `¬¬(D P = P)` gives `D P = P`.
3. If `¬¬P`, step 1 gives `¬¬(D P = P)`. Step 2 supplies the equality. Transporting the proof of `D P` along that equality proves `P`. This gives [double negation elimination and excluded middle](Lift.lean#L27).

With just the instance in step 1, [the division biconditional is equivalent to excluded middle](Lift.lean#L36). The [nine remaining biconditionals together](Lift.lean#L41) are then equivalent to excluded middle and dependent function extensionality at sorts `1, u+1`.

## Consequences for a returned table

For any `OrbitSource`, excluded middle is equivalent to the existence of a bit reading for every proposition. So the new result gives an [exact coverage criterion for the nine biconditionals](Lift.lean#L54) under step 1. If the historical family holds, then every proposition [has a unique bit](Lift.lean#L58). A total assignment of bits preserving the unit on true sentences and complements on negations must [agree with those actual readings](Lift.lean#L63).

The distinction between eliminating a double negation in a proof and identifying propositions in Lean still matters. Under the historical rules, [an implication profile](Lift.lean#L74) sends `P` to the function taking `R` to `∀ _ : PLift P, R`. [Two profiles are literally equal exactly when their propositions are logically equivalent](Lift.lean#L83). Injectivity of this map on the original propositions is [equivalent to propositional extensionality](Lift.lean#L104). Equivalently it would suffice to [identify every true proposition with True and every refuted proposition with False](JointLogic.lean#L72). Those identifications and unrestricted propositional extensionality remain open.

## A direct reduction from the eight retained schemes

The [joint equivalence](JointLogic.lean#L22) has no free table hypothesis. [Its counterpart for every table passing WholeComparison](JointLogic.lean#L68) connects it to the preceding reduction. The proof uses the same six auxiliary universe specializations as the preceding supplement. In addition to the eight instances built into `historical`, the left side retains `raw15.{0}`, `raw23.{1,1}`, `raw27.{1}`, `raw31.{0}`, `raw27.{u+1}` and `raw23.{u+1,1}` through `extra` and `transport`.

The [right side](JointLogic.lean#L12) retains **three of the original schemes together with explicit tests**. This count refers only to unchanged historical signatures. The tests also require proofs. There is no minimality claim.

| Component | Required instances or tests |
|---|---|
| `raw01` | The negative numeral equation at levels `0, u`, already known equivalent to turning a refuted equality into False |
| `raw15` | Quantification of a constant proposition over a nonempty sort at levels `0, 1, u` |
| `raw23` | Equality of dependent functions as an equality of propositions at sort pairs `(0,1), (1,1), (1,u+1), (u+1,1), (v,w)` |
| Quantifiers | Delete one coordinate at sorts `1, u, u+1`. Test that `P → ¬False` equals `¬False`. Keep the constant `¬False` quantifier tests over ordinary types at levels `0, u`. |
| Lists | Test occurrence counts and addition of repeated disjunctions at levels `0, u`. |
| Remaining earlier tests | Three literal equations, the zero-product diagonal at levels `0, u`, certificate and projective reflexivity |
| Logical strength | Stability of the particular lifted equations in step 2. In this package that is equivalent to excluded middle. |

Three steps explain the new reductions.

* [Finite evaluation](Collapse.lean#L51) recursively deletes an enumeration of the active coordinates in a predicate. Unlisted coordinates must have value `¬False`. This derives the whole finite quantifier rule `raw24` from the other conditions.
* A [single-coordinate deletion](Collapse.lean#L10) extracts one factor and leaves the rest guarded by inequality with that index. [The converse argument](Erase.lean#L83) recovers `raw27` for arbitrary guards. It handles the overlap at the extracted index using idempotence and associativity.
* The [count criterion](Counting.lean#L89) trades `raw18`, `raw21` and `raw22` for two tests. Membership with exactly `n` hits must equal `n` disjoined copies of the reflexive equation, and these copies must combine by adding counts. The proof uses a relation to count occurrences and requires no equality algorithm or choice function. Zero copies mean False. Multiple copies are kept distinct because logical idempotence alone does not justify literal equality of propositions.

## Evidence

[The inventory](logic-index.md) assigns all 162 original names to 36 distinct signatures. The logical counterparts of 153 were already proved. Nine counterparts and all 162 original equalities remain open. [The audit](logic-audit.json) leaves `newly_proved` empty.

Run `python3 -B check_logic.py` here with `../SymmetryTrack.zip` present to verify the archived input, source fingerprints, declaration inventory, root dependencies and saved evidence. Run `python3 -B replay_logic.py` for a fresh Lean 4.29.1 replay on the original workstation with compiled historical libraries. [The assembled input](logic-input.txt) contains the five Lean fragments in order. Type reconstruction and elaboration use earlier computational libraries, including Mathlib and Drk. The independent kernel replay starts empty at trust zero and imports no modules.

[The log](logic-replay.log) records 468 roots with empty axiom lists, 6,043 submitted declarations, 146 generated recursors and 4,098 proofs. The kernel rejected a corrupted proof. Each of the three membership checks preserves the hypotheses of every theorem. The new code contributes 40 theorems and 12 named definitions.
