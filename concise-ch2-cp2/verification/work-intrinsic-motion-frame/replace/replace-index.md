# Proof replacements on the original syntax

Every listed substitution passed an exact Lean expression and universe comparison and a second submission under its original qualified name. The old axiom lists describe the displaced proofs. All new entries and helpers have empty axiom lists. Each dependency count includes the named theorem itself.

The [statement comparison](replace-history.json) preserves every original printed type. The [replay inventory](replace-audit.json) includes all 70 root types, the full dependency sets and the separate substitutions. See the [external constants](replace-external.md) for the terms used from Mathlib, Batteries and Drk.

| Original theorem | Replacement | Old axioms | Dependencies | Mathlib | Drk | Batteries |
|---|---|---|---:|---:|---:|---:|
| `Concise.CompatibleCertificate.atomEquality_meaning` | [`atomEquality_meaning_clean`](Native.lean#L91) | `propext` | 179 | 1 | 25 | 0 |
| `Concise.CompatibleCertificate.polarity_meaning` | [`polarity_meaning_clean`](Native.lean#L69) | `propext` | 174 | 1 | 25 | 0 |
| `Concise.ConstructiveScope.check_of_supported` | [`check_of_supported_clean`](Scope.lean#L172) | `propext` | 188 | 0 | 23 | 0 |
| `Concise.ConstructiveScope.closedValue_of_registers_nil` | [`closedValue_of_registers_nil_clean`](Scope.lean#L145) | `Quot.sound`, `propext` | 149 | 0 | 16 | 0 |
| `Concise.ConstructiveScope.formulaNodes_substitute` | [`formulaNodes_substitute_clean`](Scope.lean#L132) | `propext` | 102 | 0 | 25 | 1 |
| `Concise.ConstructiveScope.formulaRegisters_substitute` | [`formulaRegisters_substitute_clean`](Scope.lean#L95) | `propext` | 165 | 0 | 25 | 1 |
| `Concise.ConstructiveScope.remove_absent` | [`remove_absent_clean`](Scope.lean#L42) | `propext` | 97 | 0 | 0 | 0 |
| `Concise.ConstructiveScope.remove_append` | [`remove_append_clean`](Scope.lean#L30) | `propext` | 82 | 0 | 0 | 0 |
| `Concise.ConstructiveScope.remove_commute` | [`remove_commute_clean`](Scope.lean#L55) | `propext` | 71 | 0 | 0 | 0 |
| `Concise.ConstructiveScope.remove_idempotent` | [`remove_idempotent_clean`](Scope.lean#L51) | `propext` | 118 | 0 | 0 | 0 |
| `Concise.ConstructiveScope.substituteA_of_not_mem` | [`substituteA_of_not_mem_clean`](Scope.lean#L116) | `propext` | 101 | 0 | 12 | 1 |
| `Concise.ConstructiveScope.supported_of_check` | [`supported_of_check_clean`](Scope.lean#L187) | `Quot.sound`, `propext` | 205 | 0 | 23 | 0 |
| `Concise.ConstructiveScope.supported_substitute` | [`supported_substitute_clean`](Scope.lean#L276) | `propext` | 177 | 0 | 27 | 1 |
| `Concise.ConstructiveScope.termRegisters_substitute` | [`termRegisters_substitute_clean`](Scope.lean#L78) | `propext` | 100 | 0 | 12 | 1 |
| `Concise.CubicCertificate.certified_coefficients` | [`certified_coefficients_clean`](Cubic.lean#L123) | `Classical.choice`, `Quot.sound`, `propext` | 383 | 1 | 26 | 1 |
| `Concise.CubicCertificate.coefficientFormulas_meaning` | [`coefficientFormulas_meaning_clean`](Cubic.lean#L96) | `Quot.sound`, `propext` | 233 | 1 | 26 | 1 |
| `Concise.CubicCertificate.countTerm_closedValue` | [`countTerm_closedValue_clean`](Cubic.lean#L91) | `Quot.sound`, `propext` | 183 | 0 | 12 | 0 |
| `Concise.CubicCertificate.countTerm_meaning` | [`countTerm_meaning_clean`](Cubic.lean#L86) | `propext` | 141 | 0 | 12 | 1 |
| `Concise.CubicCertificate.expanded_support` | [`expanded_support_clean`](Cubic.lean#L107) | `Quot.sound`, `propext` | 161 | 0 | 0 | 0 |
| `Concise.CubicCertificate.formula_meaning` | [`formula_meaning_clean`](Cubic.lean#L102) | `Quot.sound`, `propext` | 239 | 1 | 26 | 1 |
| `Concise.CubicCertificate.formula_meaning_all` | [`formula_meaning_all_clean`](Cubic.lean#L117) | `Quot.sound`, `propext` | 271 | 1 | 26 | 1 |
| `Concise.CubicCertificate.outside_candidates` | [`outside_candidates_clean`](Cubic.lean#L113) | `Quot.sound`, `propext` | 172 | 0 | 0 | 0 |
| `Concise.CubicCertificate.table_support` | [`table_support_clean`](Cubic.lean#L110) | `Quot.sound`, `propext` | 152 | 0 | 0 | 0 |
| `Concise.CubicCheckerBridge.certificate_translation` | [`certificate_translation_clean`](Cubic.lean#L67) | `propext` | 191 | 0 | 37 | 1 |
| `Concise.CubicCheckerBridge.coefficientCertificates_translation` | [`coefficientCertificates_translation_clean`](Cubic.lean#L55) | `propext` | 184 | 0 | 37 | 1 |
| `Concise.CubicCheckerBridge.coefficientFormulas_translation` | [`coefficientFormulas_translation_clean`](Cubic.lean#L46) | `propext` | 159 | 0 | 12 | 1 |
| `Concise.CubicCheckerBridge.countTerm_translation` | [`countTerm_translation_clean`](Cubic.lean#L40) | `propext` | 103 | 0 | 5 | 0 |
| `Concise.CubicCheckerBridge.formula_translation` | [`formula_translation_clean`](Cubic.lean#L64) | `propext` | 166 | 0 | 12 | 1 |
| `Concise.CubicCheckerBridge.sentence_meaning` | [`sentence_meaning_clean`](Cubic.lean#L30) | `propext` | 141 | 1 | 25 | 1 |
| `Concise.CubicCheckerBridge.term_closedValue` | [`term_closedValue_clean`](Cubic.lean#L20) | `Quot.sound`, `propext` | 113 | 0 | 12 | 0 |
| `Concise.CubicCheckerBridge.term_value` | [`term_value_clean`](Cubic.lean#L14) | `propext` | 67 | 0 | 12 | 1 |
| `Concise.CubicSolution.multiplicity_eq_count` | [`multiplicity_eq_count_clean`](Cubic.lean#L180) | `Quot.sound`, `propext` | 153 | 0 | 0 | 1 |
| `Concise.NativeFiniteSumSemantics.scope_independent` | [`scope_independent_clean`](Native.lean#L44) | `Quot.sound`, `propext` | 145 | 0 | 0 | 0 |
| `Concise.NativeUniquePairSemantics.equationTerms_mem` | [`equationTerms_mem_clean`](Native.lean#L24) | `propext` | 47 | 0 | 0 | 0 |
| `Concise.NativeUniquePairSemantics.independent_not_occurs` | [`independent_not_occurs_clean`](Native.lean#L14) | `propext` | 108 | 0 | 0 | 0 |

## Two remaining targets

The historical shortlist contains 37 names. These two targets have no direct replacement here.

- `Concise.ConstructiveScope.complete`
- `Concise.ConstructiveScope.derivation`
