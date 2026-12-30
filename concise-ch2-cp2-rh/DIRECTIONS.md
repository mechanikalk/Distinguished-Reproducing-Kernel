# What forces the unit step?

Start with [the contact relation and equations (4) and (5)](Directions.lean). Two names describe the same row if they have precisely the same contacts. Throughout this argument, an inverse recovers a row. There may be several names for it.

**A forward change satisfying the joint tests below has a predecessor for every row and is unique on rows.** It acts as addition by the unit. Moving that same change to other positions gives addition by every point.

The primitive definitions remain unchanged. The work here concerns which additional propositions are sufficient for the earlier recovery theorems and which of those propositions can be proved from the others.

## What is still required

The [relational tests](RHContactSeed.lean#L53) refer to a relation Q and a mark e. All the following conditions concern the same state.

1. Contacts are symmetric and e contacts itself. This chooses the self-contacting presentation of the pair.
2. Every live comparison at e is reproduced by the two opposite readings of a detectable cell, as in the [comparison rule](RHRepeatReading.lean#L25). Each point has a representative in the direction of e with the same reading at e.
3. There is a [pair of transports](RHContactMotion.lean#L22) taking the two inputs of the relation to new inputs. Each is total and onto. Together they preserve and reflect contacts. Preimages of a common output belong to the same directions. The first transport takes f to e and e to a self-contacting point. It puts each point out of contact with its original direction.
4. Agreement at both e and f recovers agreement of the whole row.
5. There exists a [forward change](RHContactForward.lean#L22) with an output for every input. It preserves agreement in every nonblank direction and leaves the f-reading unchanged. Some image of f contacts e.
6. For each x contacting e there is a pair of transports preserving contacts between their two inputs, with the same surjectivity and direction requirements as in item 3. Applying its first transport to both x and e preserves that contact and moves x to a point silent on the direction of f.

The transports in items 3 and 6 already have preimages. The predecessor theorem concerns the separate forward change in item 5. Its existence remains an input. A premise can restrict which states qualify while leaving no choice in the resulting operation. The [equivalence](RHContactDirections.lean#L56) says these tests hold precisely at a self-contacting mark supporting a solution. It does not derive the whole list from (4) and (5).

## What the proofs recover

* [An exact symmetry](RHContactMotion.lean#L97) follows from the pair of transports plus agreement at one marked contact. The same transport can now be used on both inputs throughout the table.
* [A blank row](RHContactSeed.lean#L23) is forced by reading f in direction e. The one hit in item 5 [fixes the image of the blank](RHContactSeed.lean#L38) to be the unit row. Joint agreement also supplies [the transverse cover](RHContactColumn.lean#L54) and [the placement on the reference axis](RHContactOutput.lean#L47).
* Write R for the perpendicular motion. Take n with R(n) = f and R(f) = e. [The forward change sends n to the blank](RHContactForward.lean#L63). The proof uses the image of f to construct a second direction on which the changed n is silent. A live axial point would have a contact there. The [corner proof](RHContactCorner.lean#L86) independently shows that **every** compatible total combination with neutral blank sends (e,n) to a blank.
* [Reversibility](RHContactReverse.lean#L23) follows by expressing the forward change in a scale taking e to n. The composition fixes the blank and preserves the transverse reading, so [it fixes every row](RHContactRigid.lean#L22). This supplies preimages and reflection of directional agreement. The proof allows all names of each output row.
* [Uniqueness](RHContactUnique.lean#L39) follows by composing one candidate with the inverse of another. This proof for a fixed transverse reading precedes the construction of addition.

[The frame theorem](RHContactSeed.lean#L63) collects these results. Its proof can be replayed without a field, a scalar operation, a cubic evaluator or a pre-existing solution.

## From the step to arithmetic

[The chart is built directly from the frame](RHContactUnique.lean#L59). [Each allowed change is addition by e](RHContactUnique.lean#L70), including changes with different admissible transverse marks. The chart and arithmetic proofs avoid both cubic tables.

To compute a + x by [the relational construction](RHContactArithmetic.lean#L22), move a onto the reference direction, express the forward change at the scale taking e to that representative, and move the result back. The blank case keeps the original row. [The addition theorem](RHContactArithmetic.lean#L36) identifies the resulting relation with intrinsic addition on all points. [Scalar multiplication](RHContactArithmetic.lean#L65) uses a paired change whose first image of e is the scalar, with a separate blank case. The identifications use the recovered arithmetic laws.

The [recorded result](RHContactClosure.lean#L40) includes these operations, the recovery criteria, strict growth of reachable labels and the observation test in which the two exponents range independently. In that family both exponents must be the row of (e + e) + e. The observation family limits the scope of the exponent claim.

## Starting from a table

The [second criterion](RHContactCriterion.lean#L22) tests a proposed table L. It uses exact re-evaluation of L, which explicitly contains the cubic and reciprocal. This route is useful for checking a proposed solution. The preceding construction of the frame from directions is independent of that evaluator.

Under the table tests, the [blank](RHContactBlank.lean#L73), [directional representatives](RHContactColumn.lean#L23), and [a compatible combination with a cancelling pair](RHContactCell.lean#L117) follow from the entries. [Both inverse laws](RHContactInverse.lean#L45) follow before assuming a group law. The [reconstructed pair](RHContactOutput.lean#L62) uses L itself and the computed first face. The [comparison of the criteria](RHContactDirections.lean#L64) makes the remaining unit and recovery conditions explicit. The [nine-point example](NINE.md) explains why agreement with the evaluator alone is insufficient.

The [earlier literal statement](RHContactClosure.lean#L23) additionally requires unique names on the reference axis. The [constructed example](RHContactClosure.lean#L78) supplies this condition, the relational tests and the table tests with no proposition inputs. Recording a conditional theorem preserves its hypotheses.

## Verification

Run `python3 -B audit/check_direction.py` from this directory to replay the proofs with one guarded Lean worker. Add `--inventory` for the [saved inventory](verification/direction/inventory.tsv) and [group counts](verification/direction/totals.json) without running Lean.

The 21 modules add 73 theorems and five definitions. All have empty axiom lists. The combined check replayed 6,652 declarations at trust level zero in an empty Lean environment, recorded 5,072 whole theorem statements and rejected a deliberately corrupted proof of existence. It checked 14,924 proposition binders across the dependency tree. This count includes local and repeated hypotheses. It does not measure the number of independent assumptions.

| Independently replayed group | Declarations | Theorems |
| --- | ---: | ---: |
| Relational tests | 26 | 0 |
| Geometric predecessor | 99 | 44 |
| Preimages and reflection | 151 | 80 |
| Recovered frame | 174 | 97 |
| Uniqueness of the change | 167 | 94 |
| Contact description of addition | 19 | 0 |
| Arithmetic identification | 926 | 745 |

Groups overlap. The arithmetic check rejects dependencies on either cubic evaluator, the completed solution predicate, the older literal datum or the constructed example. The frame and uniqueness groups additionally exclude the arithmetic operations. The final observation and existence theorems do use the later parts of the development. All checks rely on Lean's type theory and kernel.
