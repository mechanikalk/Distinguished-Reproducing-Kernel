# Checked positive-foundation extension

This isolated package adds two general inference forms to the existing finite-combined native calculus. It never changes a frozen checker or a main-copy module.

* `normZero` elaborates arbitrary scalar terms, locates an explicitly indexed context formula, checks that it is exactly the corresponding sum of two squared norms equal to zero, and returns one selected zero component.
* `numeralNonzero` rejects zero and derives nonzero for every positive natural numeral. The numeral syntax represents 2 as `add one one`.

`NativePositiveCore.old_check_preserved` and `combined_check_preserved` prove that mapping each old rule into the left sum branch preserves every Boolean proof check. This is an acceptance-preserving, model-sound extension. It is not proof-theoretic conservativity: the added rules can certify old-language propositions that the earlier checker did not certify. No new certificate is described as passing that earlier checker.

`NativePositiveMeaning` states the exact two semantic requirements and proves general soundness. `NativePositiveGaussian` discharges them from the already proved anisotropy and characteristic zero of the concrete Gaussian-rational field, then proves soundness of the complete extended inference. There are no `axiom` or `sorry` declarations and no Mathlib or Drk imports in this package's import closure. Lean foundational axioms are measured separately and are not claimed eliminated.

`NativePositiveCertificates` contains actual closed proof trees for anisotropy, nonzero two and existence of additive halving commuting with the exact phase-one companion. Halving uses the previous conditional certificate as raw proof data, embedded in the new rule sum, and applies the new checked nonzero-two proof. The full resulting trees are Boolean checked again. `NativePositiveCodecs` serializes all rule fields with exact round trips and proves numeric acceptance via exact decoding and those actual checks. No rule tag denotes a whole target theorem.

`NativePositiveConclusions` interprets the exact new anisotropy and halving codes over the constructed field without additional assumptions. The general meaning module also exposes a boundary for separately proved interpretations. This does not derive the full complex carrier, completion, primitive datum uniqueness, or original execution-source admission. Root's separate legacy membership bridge supplies any connection to that execution datum explicitly.

Build evidence uses strict pinned `lean -o` only, records source snapshots and direct imported artifacts, and preserves failed setup attempts. `PositiveAxioms` provides compiled ownership and Lean builtin axiom closures for every declaration in these six modules, along with the complete imported module-name inventory. This bounded evidence is not a fresh whole-project build or a complete physical import-forest/type-body graph audit.
