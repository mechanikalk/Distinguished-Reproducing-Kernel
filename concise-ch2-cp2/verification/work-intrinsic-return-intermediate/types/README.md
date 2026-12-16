# Historical support and proof search

[Support proofs](Repairs.lean) · [Five completeness statements](Bridge.lean) · [Evidence](types-audit.json)

## Which statements are recovered?

The archived audit classifies 2,271 historical statements with dependencies in their types. After earlier proof repairs, 24 of these have types that reach just quotient soundness and propositional extensionality. This supplement checks all 24 at their original universe levels.

* **21 historical theorems** replay at their exact original types. The previous comparison covered 19. Of these 21, 19 used `Classical.choice` in their original proofs. The new replay needs only `Quot.sound` and `propext` for every one of the 21.
* **Three historical completeness statements** join the two direct search statements from the separate open search class. All five are individually equivalent to the same restricted fixed-point assertion. The kernel checks the new proofs of equivalence. The assertion itself remains open.

The two additions to the first group are the equivalences for inductive support and recognition. The proof [translates each constructor in both directions](Repairs.lean#L54), using the earlier register membership equivalence to translate the freshness conditions. The old Boolean recognition theorem then follows from the constructive list checker. This avoids the older proof route through classical decidability.

## Why fixed-point existence remains a distinct step

For a formula, the archived search construction tests each natural number as an encoded proof. It builds an involution on pairs of a natural number and a Boolean. A fixed point marks the least accepted proof code. This involution is a proof-search construction, separate from a symmetry of a geometric chart.

At a closed, supported, true input with the original finite-set hypotheses, [nonnull](Bridge.lean#L28) proves at most one fixed point and rules out every point moving. Extracting a point from this negative statement is the remaining issue. The restricted rule `scOne_return` asks for that implication only on the checker streams of closed supported formulas.

[exactFive](Bridge.lean#L39) identifies this precise rule with each of the five old statements. Their conjunction also characterizes [existence of a canonical proof selector](Bridge.lean#L47). The five equivalences [can be recorded at every finite depth](Bridge.lean#L58) under whole comparison. This records the equivalences themselves. A proof of any of the five positive completeness statements is still missing.

## How to verify

Run `python3 -B replay.py` from this directory to check the archive pin, reconstructed Lean input hash and saved evidence. Run the following on the original installation to repeat the kernel check.

```sh
ulimit -s 65520
python3 -B replay.py --replay
```

The script extracts earlier work from the pinned [parent archive](../ReturnOrbit.zip), including the constructive search proof and the list and Cauchy repairs. It checks the proofs in a fresh kernel environment at trust level zero with no imported modules. It explicitly adds quotient soundness and propositional extensionality for the historical comparison. Selected Mathlib and Drk declarations occur in this separate replay. The final environment contains 9,641 declarations including 5,979 theorems.

Two independent replays checked the proof dependencies. An additional replay confirmed the same declaration and theorem counts, signatures and axiom lists, then checked the recording of all 5,979 theorems on the constructed table, on the countable complex model and universally under whole comparison. Universal recording was also checked at every finite depth. All these records share the dependencies of the historical comparison.

The checker compares original and replayed types and universe parameters and rejects a corrupted proof for each of 21 targets and six bridge theorems. For the five open statements it compares each named proposition with its historical type expression, checks its levels, and verifies that the old proof is absent. The audit gives the name, type and axiom lists before and after replay for the targets and bridges. The 2,271 historical types and both search statements remain open for unconditional credit.
