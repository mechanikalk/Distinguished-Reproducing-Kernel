# Lean Map: Finite Boundary Load and Cosmological Reclosure

Planned canonical module:

- `Drk.Papers.Cosmology`
- `Drk.Papers.Cosmology.BoundaryLoad`

## First Formal Layer

The first Lean pass should avoid physical correspondence language and formalize:

- normalized metric-response size from nonnegative channel terms;
- positive parameters for radius, load density, observed energy, and projection factor;
- formal S3 contact measure `VolS3 R = 2 * pi^2 * R^3`;
- boundary-load functional `Epartial tau R = tau * VolS3 R`;
- radius selection from `Eobs = eta * Epartial tau R`;
- unit projection for closure-exhaustive single-branch reclosure;
- observed-sector accounting ratio for partial targets.

## Second Formal Layer

After the boundary-load algebra is stable, add the Planck-normalization layer:

- projected branch-background coupling
  `Gbar_K = average_mu_star (G_K q u A Theta)`;
- weak-field comparison interface `G_N ~= Gbar_K`, outside the closure core;
- Planck constants `E_P`, `ell_P`, and `tau_P = E_P / ell_P^3`, with
  `ell_P^2 = hbar * Gbar_K / c^3` in the branch-background representation;
- Planck-scaled load density `tau_max = alpha * tau_P`;
- reclosed Planck contact volume `V_P_plus = E_P / tau_max`;
- inferred reclosed Planck length `ell_P_plus = V_P_plus^(1/3)`;
- theorem: if `ell_P_plus = ell_P`, then `alpha = 1`;
- theorem: if `ell_P` is invariant and the phase/quantum normalization is fixed,
  then `Gbar_K_plus = Gbar_K`;
- corollary: reclosure-invariant Planck normalization gives
  `tau_max = tau_P`.
- dimensionless contact capacity
  `Npartial R = 2 * pi^2 * (R / ell_P)^3`;
- corollary: `Epartial tau_P R = Npartial R * E_P`;
- invariant-branch mass formula `Mbranch = Npartial R * m_P` under unit
  projection;
- theorem: if `Npartial` and the Planck unit are preserved across a
  closure-exhaustive reclosure class, then all complete released branch masses
  in that class are equal;
- projection-drift theorem: assigning complete branch energy
  `eta * Npartial R * E_P` is equivalent to `alpha = eta` and therefore changes
  the inferred Planck length unless `eta = 1`;
- future Manyverse formalization must prove a global cover/overlap/timing law
  whose total projection is one before fractional local projections are
  admissible.

## Imported Interfaces

The zero-response obstruction should initially be split into imported interfaces
from the FPL/thermodynamics layer:

```text
FPL exact response nondegeneracy
Thermodynamics.ThirdLawInterpretationData.third_law_temperature
metric-response size tends to zero
-> not an exact metric-resolved closed-state representation
```

The reclosure bridge should initially be imported as a boundary-residue
completeness interface:

```text
closure-persistent exact continuation
metric-active continuation excluded
imported FPL boundary/contact-complete residue class
-> boundary/contact closure state
```

The `S3` bridge should initially be imported as a standard-contact-residue
interface:

```text
ExactNormalizedMeasureData.boundaryContactResidue_standard
compact saturated boundary/contact closure state
-> S3_R contact representative
```

No Lean declarations have been created for this paper yet.
