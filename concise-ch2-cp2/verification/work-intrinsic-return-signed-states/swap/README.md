# What one Boolean swap implies

[Core theorem](Swap.lean#L57) · [Exact row criterion](Swap.lean#L92) · [Historical comparison](Historical.lean#L26) · [Dependency paths](paths.json)

If the lists `[false,true]` and `[true,false]` name the same element of Lean’s permutation quotient, **dependent function extensionality follows in every pair of universes**. This means two dependent functions that agree at every input are equal. The equality of quotient elements is a hypothesis. The proof never calls `Quot.sound`.

The first bit distinguishes the representatives. Given pointwise equal functions, use that bit to select one of them. Each individual coordinate then has a well-defined lift through the quotient. Assemble the lifted coordinates into a row and apply congruence to the hypothesized equality. [This argument](Swap.lean#L48) works for any two representatives distinguished by a Boolean test. [If function extensionality fails](Swap.lean#L62), quotient-equal names agree on every Boolean test, so the quotient map is injective on any type with decidable equality.

There is an exact converse for the **row statement**. For every table whose individual coordinates are invariant under permutations, equality of the two rows at these lists is equivalent, as a universal rule, to dependent function extensionality. [This equivalence](Swap.lean#L43) uses no quotient primitives. It does not establish the literal quotient equality from function extensionality.

## Historical scope

Each of the [three historical compatibility statements](Historical.lean#L8) for multiset union, erasure or adjoining a head implies this logical principle. The proof uses lists of two Boolean values, with a prefix for the third statement, and lifts those values for larger universes.

Assuming the literal two-list equality, Lean proves [three assignment statements and one affine tail equality](Historical.lean#L43) and the [inverse-forgetting condition](Historical.lean#L55). The conjunction of the [eight earlier calibration statements](Historical.lean#L60) then reduces exactly to separating the stored rational Cauchy classes of zero and one. Neither the swap hypothesis nor that separation has been discharged. No historical entry changes status.

The archived graph of 2,271 open types contains paths to these helpers for 442 distinct names, after dropping all theorem bodies. Union occurs for 440, erasure for 13 and adjoining a head for 393. These counts overlap. The paths apply to the historical definitions. They do not show that every possible formulation of an individual target requires function extensionality.

## Reproduction

Run `python3 -B check_swap.py` for offline validation. With the bundled predecessor archive present, this also recomputes all paths and checks the historical source against that archive.

Run `python3 -B replay_swap.py --core` with the parent Lean 4.29.1 wrapper to check [Swap.lean](Swap.lean) using only the default Lean environment. A second pass adds the [audit code](Audit.lean), then checks the dependency closure in an empty kernel at trust level zero. The [core log](swap-replay.log) records 16 empty axiom lists. The [core audit](swap-audit.json) covers 93 submitted declarations including 20 theorems and five additional generated recursors, 98 in total.

For both passes and the historical comparison, run the following on the original separate workspace.

```sh
ulimit -s 65520
python3 -B replay_swap.py
```

The comparison loads the compiled historical project including Mathlib to read original expressions. The compressed historical source is a copy of `work-intrinsic-dual-chart/types/types-input.txt`. The script uses lines 33–4516 and the repair table at line 5696, dropping its unused final list-append repair. The [historical audit](history-audit.json) checks 16 expression comparisons, including the four theorem conclusions after removing just the swap premise. It unfolds the extracted finite-index proof where necessary. Each compared original proof is absent from the replay. The 72 supporting proof replacements retain their types and universe parameters.

This separate empty kernel checks 1,822 submitted declarations, including 819 theorems and two historical opaque real wrappers with bodies, plus 122 generated recursors. All 30 named roots report empty axiom lists in the replay. Both kernels admit Lean’s four quotient primitives via the kernel quotient declaration, reject a corrupted proof for each theorem root, and reject reflexivity on both concrete swaps. Neither count adds to the main signed-state replay.
