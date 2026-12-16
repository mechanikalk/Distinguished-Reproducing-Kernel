# Actual rational uniform-space completeness

These two modules prove completeness of the existing concrete Gaussian-rational Cauchy quotient. They do not change that carrier or assume a complete scalar structure. No Mathlib or Drk modules are imported.

`NativeCauchyScalarUniformity.Close x y epsilon` means that some Cauchy representatives of the classes `x` and `y` have eventual squared-norm difference below the positive rational tolerance. This is an intrinsic predicate on quotient classes: its witnesses explicitly represent those classes. It is a uniform-neighborhood relation, not a claimed numerical metric or exact open metric ball. The source proves controlled transport to any fixed representatives, symmetry, monotonicity, a factor-9 triangle estimate, separation, density of embedded Gaussian rationals, convergence of every original representative to its class, and uniqueness of limits.

`NativeCauchyScalarComplete` chooses Gaussian approximants to a class-Cauchy sequence at radii `1/(n+1)`. Their ordinary Gaussian Cauchy property is proved from the class-Cauchy hypothesis and the triangle/transport estimates. The actual quotient class of that sequence is the constructed limit. `complete_unique` states that every class-Cauchy sequence has a unique limit. `embedded_cauchy_iff` proves exact agreement between the induced Cauchy notion and the original Gaussian sequence notion. There is no supplied completeness or metric-existence hypothesis.

This supplies a separated, complete rational uniform structure on the scalar quotient. It does not itself identify that quotient with the original full complex carrier, complete the section space, or prove that a primitive datum uniquely selects the carrier. Those are separate claims. The construction uses classical choice for the dense approximants and retains the measured standard Lean axioms.

`summary.json` binds selected strict Lean 4.29.1 direct-olean builds and a complete module-owned builtin-axiom inventory. Declaration counts include generated helpers. The evidence is bounded to current sources, build snapshots/artifacts, compiler, direct dependency hashes, logs and builtin axiom results; it is not a fresh full external artifact-forest or type/body dependency audit. The failed first uniformity build is preserved (an unavailable rational-transitivity lemma name, replaced by the existing arithmetic prover).

All earlier work, including the `work-native-section-completion` checkpoint and original `v2`, remains unchanged.
