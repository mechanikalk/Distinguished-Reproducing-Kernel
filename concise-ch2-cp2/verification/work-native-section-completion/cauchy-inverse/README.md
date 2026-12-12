# Actual inverse on Cauchy scalar classes

This isolated package constructs inverse for the concrete quotient of Gaussian-rational Cauchy sequences supplied by `cauchy-scalars`. It imports no Mathlib or Drk, and assumes no inverse, field or limit law about the quotient.

`NativeCauchyInverseEstimates` proves squared-modulus bounds directly in the existing concrete Gaussian field, including the exact inverse-distance identity and its quantitative consequence when both inputs are bounded away from zero.

`NativeCauchyInverseSequences` proves that every Cauchy sequence not equivalent to zero is eventually bounded away from zero by some positive rational squared modulus. That bound is a conclusion, not an input. It then proves that termwise inversion is Cauchy on nonzero classes, respects their equivalence, and gives both multiplicative identities up to equivalence.

`NativeCauchyTotalInverseValues` handles the necessary zero case explicitly. A representative equivalent to zero is sent to the constant zero sequence; otherwise it is inverted termwise. This total construction is Cauchy and respects equivalence for every pair. Arbitrary null Cauchy sequences cannot in general be inverted termwise. The branch is noncomputable and uses classical propositional case distinction; this is stated explicitly rather than hidden as an inverse or limit assumption.

`NativeCauchyScalarInverse` lifts that construction to the actual quotient. It proves zero maps to zero, the Gaussian embedding preserves inverse, both nonzero inverse identities hold, and inverse is unique and involutive. These are derived conclusions, not fields assumed of an abstract structure.

`NativeCauchyScalarField` assembles the actual `Lean.Grind.Field` instance from those proved ring and inverse laws. Integer powers, inverse preservation by the Gaussian embedding, conjugation of inverses, multiplication of inverses and halving are derived. No class field is left as an assumption.

The starting Gaussian field, the actual Cauchy sequence carrier, classical logic and measured Lean foundational axioms remain explicit. Merely forming this quotient does not assert completeness, identify it with the original full complex carrier, construct a completed section space, or establish primitive datum uniqueness.

Strict pinned `lean -o` builds retain failed attempts and exact source snapshots. `CauchyInverseAxioms` inventories every declaration owned by these five modules and its builtin axiom closure, and records all imported module names. Current direct import pins and tool/source/artifact identities are checked by `summary.json`; this bounded evidence does not claim a fresh full physical import-forest or type/body graph audit.
