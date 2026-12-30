# Recovering the kernel from repeated values

Take one of the two tables in a solution. Erase all its output labels and retain the positions of equal answers. More precisely, for the table $F$ retain only

$$
E(x,y,u,v)\ \Longleftrightarrow\ \exists z,\ F(x,y,z)\land F(u,v,z).
$$

The positions remain on the same carrier. This experiment uses the whole pattern. It requires neither a marked position nor a distinguished output value.

The [selection theorem](anchor/RHAnchorClosure.lean#L42) has one proposition input, `Concise.ContactInput.datum Q`. It supplies an accepted pair. From the pattern of either face of **any** accepted pair, it recovers a presentation satisfying the datum, the same set of admissible units and exactly the original observations at each unit. It records these statements in the solution. The input and observation rules in the bundled base are unchanged.

## Reading the pattern

1. A total motion of positions preserves the readings when every cell shares an output with its image. All the information for this test is in $E$. Recover equality of point rows, the actions respecting those rows and the central motions of order four. [Their squares](anchor/RHAnchorPattern.lean#L37) give the opposite of a point. Write $n=-x$ for this relation. Several names may represent that row.
2. [Test a cell](anchor/RHAnchorDetect.lean#L65) by comparing it with every cell with the same answer. Whenever $E(x,y,u,v)$, require $E(n,y,m,v)$ for all $n=-x$ and $m=-u$. The cells passing this test are [precisely the contacts](anchor/RHAnchorDetect.lean#L68) of the original face. This identifies the blank output class without being told its label.
3. Call the resulting relation $A$. A diagonal contact identifies the partner presentation. In the other case the presentation is compact. Normalizing $A$ gives the same [cubic action](SHEAR.md), expressed in scalar notation by $a=(1+r)^3 b$. The forward reading uses $b$ equal to the unit. The partner reverses the action at the opposite point away from the pole, and reports the blank at the pole.

The two new definitions, [PatternOpposite](anchor/RHAnchorPattern.lean#L23) and [PatternContact](anchor/RHAnchorDetect.lean#L65), name the first two tests. Both take only the pattern and the two points being tested.

## Why the zero class is distinguished

On the compact face the output is the cube of $d=1+r$. When $d=0$, every cell sharing its output has the same pairing row, so its partner values agree. When $d$ is live, multiply it by each of the [two distinct nonidentity cube roots of unity](anchor/RHAnchorLevel.lean#L21) constructed within the recovered arithmetic. Both rotations leave the cube unchanged.

If the partner were constant throughout this class, the [two-face calculation](anchor/RHAnchorLevel.lean#L38) would force both rotated pairings to equal the opposite of the original pairing. Cancellation would identify the two roots. This proves the [compact test](anchor/RHAnchorLevel.lean#L66). Reversing the opposed cells, including the blank case, gives the [partner test](anchor/RHAnchorDetect.lean#L24). No selection of a particular root enters the contact test.

## Exactly what the labels contribute

For a cell with output $z$, applying the recovered action to $p$ returns that very output if and only if $z$ is blank or $p$ represents the unit. This [calculation](anchor/RHAnchorCell.lean#L35) uses both directions of the equation for scalar multiplication.

* Keep one nonblank answer and its position on either face. [Both tables are recovered entry by entry](anchor/RHAnchorDetect.lean#L88), including every name of each output row. The formula reads the face order from the diagonal.
* Keep both answers at any one position. [They cannot both be blank](anchor/RHAnchorCell.lean#L49), so the [joint test](anchor/RHAnchorCell.lean#L62) always works, even at a pole. [Uniqueness](anchor/RHAnchorClosure.lean#L84) holds across different presentations of the same pattern.
* Keep only the coincidences and blank answers. [Moving to the opposite unit](anchor/RHAnchorCompare.lean#L90) preserves all of them and changes every nonblank answer on both faces. This is why the pattern determines the family and a live answer determines its calibration.

For an arbitrary proposed $E$, [the converse](anchor/RHAnchorReturn.lean#L54) gives an exact recognition test. Form $A$ from $E$ as above. Then $E$ occurs in a solution exactly when $A$ satisfies the formal datum and the action computed from $A$ gives back $E$. Two positions must act identically on every input and output precisely when $E$ relates them. This theorem retains the requirement that the recovered relation satisfy the formal datum.

## Perpendicular motions and reproduction

On the presentation with a diagonal contact at $e$, [an incoming mark](anchor/RHAnchorTurn.lean#L24) admits a perpendicular motion carrying it to $e$ exactly when it contacts itself and $e$ is silent along that mark. For any such two marks the [canonical turn](anchor/RHAnchorTurn.lean#L71) contains all names representing the outputs of any compatible motion. Two steps are exactly additive opposition. Three forward steps give the inverse, and four steps return the initial row.

The [partner proof](anchor/RHAnchorContact.lean#L24) applies the earlier lemmas to the partner on its own contact relation. It reconstructs the blank, proves the unit cannot be a pole value, and identifies contacts by agreement with the marked diagonal output. The [direct uses](verification/anchor/direct.tsv) complement the [automatically matched arguments](verification/anchor/occurrences.tsv). The earlier matcher left nine perpendicular-motion arguments and five reproduction arguments unmatched. All fourteen are supplied here in actual theorem applications. These proofs use a solution, which the datum provides.

## Verification

The [new inventory](verification/anchor/inventory.tsv) covers ten modules with 30 theorems, two definitions and four helpers generated by Lean for pattern matching. The [audit](audit/check_anchor.py) compares the previously checked declarations and their proof arguments to the [joint register](REGISTER.md). The larger conjunction of all 11,470 theorem statements and its applications was constructed and read back on one solution, including the equivalence for arbitrary input relations.

The [replay](verification/anchor/totals.json) checked 14,468 declarations in an initially empty Lean kernel at trust level zero, with 89 additional recursors generated by the kernel. There are no axiom declarations, proof holes or Mathlib dependencies in the checked proof terms. This describes what the Lean kernel checked. The kernel and its underlying logic are still used.

The automated applications cover 13,176 of 38,125 outer proof argument occurrences. The direct check above accounts for fourteen further occurrences by inspecting applications in the proof of `anchor_contact`. The remaining positions in the general inventory include local hypotheses of conditional theorems. Recording a proof of an implication keeps its hypotheses. No inference from membership alone discharges an arbitrary hypothesis.

From the extracted folder, inspect the evidence and run the negative tests with

```sh
python3 -B audit/check_anchor.py --inventory
python3 -B audit/test_anchor.py
```

For a fresh replay use `python3 -B audit/check_anchor.py`. It uses the same serial guard as the base package and a 9,536 MiB limit. The pinned Lean executable and support data are checked before compilation. Set `MODULAR_LEAN` to the matching Lean executable if needed.
