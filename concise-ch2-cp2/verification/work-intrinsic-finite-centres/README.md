# When can a centre be kept through every cutoff?

[Selection](FiniteSelection.lean#L65) · [The exact input](FiniteSelection.lean#L43) · [Input inventory](Inputs.md) · [Cubic example](FiniteEntry.lean#L31) · [Proof inventory](theorems.json)

For a table F with local return and copying, Lean identifies **two equivalent ways of exchanging quantifiers**. One concerns points on a single axis. The other concerns recomputing every label in the whole table. The equivalence uses no classification of spaces.

## The geometric statement

Fix a [list of unit expressions](../work-native-intrinsic-limits/NativeFlowIndex.lean#L18) U. At mark k each printed point is the centre of an incidence ball of squared radius 1/(k+1). The point, the radius and the ball are all described by incidence. [Compatibility](../work-intrinsic-real-axis/AxisBalls.lean#L46) means no two balls are disjoint. In Lean this is a double negation of the existence of a common point for each pair.

Write [Through(j,z)](FiniteRule.lean#L45) when z is axial and adding z as another centre at marks 0 through j preserves compatibility. **All original balls stay in the list**, even those after j. Only the added copies of z stop at the cutoff. The rule for every printer U is

    (∀ j, ∃ z, Through(j,z)) → ∃ z, ∀ j, Through(j,z).

All j here are marks. The conclusion is stronger because the same z must serve at every mark. The proof uses no choice of a sequence of finite witnesses.

* [Finite stage](FinitePrefix.lean#L46). For a fast printer with the indicated incidence structure, take the actual sample at j. It lies in all earlier balls. For compatibility with a later ball use a sample after both marks. This gives the antecedent constructively.
* [All stages](FiniteRule.lean#L54). Any two marks admit a common cutoff. A single z working at every cutoff gives exactly the constant extension of the full list.
* [Recovery](FiniteRecovery.lean#L46). Under local return and copying, this rule is equivalent to [Stationary](../work-intrinsic-real-axis/AxisBalls.lean#L62), which ranges over every pairwise compatible list without requiring finite extensions in advance. The argument transports the two quantifiers to flags and back. A lifted centre is unambiguous because fibres over the axis are singletons.
* [Whole table](FiniteRecovery.lean#L71). Under those same hypotheses the rule is equivalent to the following assertion. For every generated readout and every x,y,z, accepting the comparison at every cutoff is equivalent to accepting it using persistent images. This gives [selection](FiniteSelection.lean#L65), including the recovered arithmetic, quadrance and spread, fixed scalars, and a closed whole comparison on flags.

## A table that separates the quantifiers

The [positive cubic model](../work-intrinsic-design/DesignEntry.lean#L25) uses the constructed complex extension of a countable scalar tower. It has whole comparison and a positive finite reproduction formula using affine samples, even for homogeneous endpoints. [On that very table](FiniteEntry.lean#L31), one compatible fast list has a centre at every cutoff and excludes each proposed permanent centre at every sufficiently late cutoff.

The [printer](FinitePrinter.lean#L25) gives real samples. The [numerator and denominator](../work-intrinsic-escape/EscapeNested.lean#L21) start at 0 and 2. Each step multiplies both by 4 and adds a digit 0 or 3 to the numerator. The digit excludes the next listed scalar. For a point whose first coordinate has real part listed at position n, put d = 2·4^(n+1). At every mark m ≥ 4d² + n + 1, its ball is [disjoint from the sample ball](FiniteSeparation.lean#L46) of the same squared radius. The estimate uses just this pair, so even double-negated overlap fails. The [compiled statement](FiniteFailure.lean#L30) includes actual finite witnesses and eventual disjointness for every candidate.

This example also fails copying. It leaves open whether copying together with local return can force the common centre. [Existence of a passing table](FiniteSelection.lean#L94) is equivalent to existence of a closed whole function table. Neither unconditional existence nor analytic identification with CH²/CP² follows here. Local return and copying still require derivation from the primitive datum.

## Checks and limits

Two clean builds with the pinned Lean 4.29.1 toolchain give identical reports. The local [theorem inventory](theorems.json) covers 19 theorems across nine mathematical modules. There are three definitions and two compiler-generated matchers. The [entry point](FiniteEntry.lean) combines [real-axis selection](../work-intrinsic-real-axis/README.md) and [positive reproduction](../work-intrinsic-design/README.md) in this separate development.

| Root | Submitted declarations | Theorems | Additional recursors |
| --- | ---: | ---: | ---: |
| select_finite | 11,844 | 8,674 | 235 |
| finite_iff_commute | 11,430 | 8,344 | 233 |
| cubic_escape | 12,351 | 8,949 | 243 |
| All 19 together | 12,935 | 9,437 | 244 |

[Kernel replay](FiniteReplay.lean) uses an empty environment at trust level zero and rejects axioms, quotient primitives, partial or unsafe definitions and every dependency from the [37 historical family modules](forbidden.txt). Those modules occur on the ordinary import path. Neither Mathlib nor Drk is imported. The two abstract proofs use no field-model declaration. The concrete example constructs its field internally. The separate proof of [failure](FiniteFailure.lean#L55) has no dependence on copying or the previous failure of closure.

In the combined replay each of the 9,437 theorems has two further membership proofs. One is in a fixed incomplete table, the other conditional on a whole realization. [Recording the existence equivalence](FiniteEntry.lean#L46) retains its logical content and all hypotheses. It does not establish existence of a passing table or justify the type theory itself.

Run from this directory.

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B probes/query.py RealAxis.select_finite --to RealAxis.prefix_centre
python3 -B probes/query.py Escape.cubic_escape --to Escape.diagonal_step
python3 -B probes/query.py Escape.finite_failure --to ExtensionTest.Copies
```

The last query should find no dependency path. Add `--rebuild` to the first command for another clean compilation and replay. The [standalone checker](proofs/Check.lean) requires the proofs directory and pinned Lean installation, configurable with `CENTRES_LEAN_ROOT`. It compares the 108 project declarations in the [standalone formulation](proofs/Datum.lean) within the 122-declaration input closure. The checker runs in Lean. Each target proof archive is checked with zero imports and zero axioms. See the [direct](proofs/Direct.log) and [combined](proofs/Finite.log) receipts, [historical controls](probes/Scope.log), [proof graph](probes/declarations.jsonl) and [audit summary](foundation-progress.json).
