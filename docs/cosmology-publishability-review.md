# Cosmology Publishability Review

Reviewed papers:

- `../papers/finite-boundary-load-cosmological-rebranching/tex/main.tex`
- `../papers/manyverse-reorigin-covering/tex/main.tex`
- `../papers/inflation-s3-gate/tex/main.tex`

Target standard:

```text
FPL / thermodynamics style:
definitions -> theorem packages -> proofs -> corollaries -> physical identifications
```

The cosmology sequence should be developed in this order:

```text
death / boundary-load rebranching
-> manyverse reorigin covering
-> inflation as the S3-only gate
```

## Aggregate Findings

### 1. FPL primitive mismatch

All three cosmology papers still phrase the upstream primitive as

```text
T_K(Sigma) = K
```

The FPL manuscript and Lean formalization now use the state-level closure form:

```text
T_K(Sigma) = (K, Sigma')
K strictly contained in Sigma'
```

This is not cosmetic. The cosmology papers need to import exact closure as preserved kernel data inside a richer closed state, not as a collapse of the whole closed state to `K`. This should be fixed before further polish because it changes the way "active response", "boundary/contact load", and "branch release" are stated.

### 2. The death/rebranching paper is closest to publishable

The first paper already has the right shape:

```text
import FPL/thermo
define metric-resolved branch
state zero-response obstruction
define S3 boundary/contact state
derive load and radius algebra
only then identify Big-Bang-like release
```

Its main weakness is that the zero-response obstruction is still proved by explanatory prose rather than by a clean theorem package imported from thermodynamics. For FPL-level rigor, the paper needs a named imported structure, something like:

```text
ThermodynamicClosureObstruction
  exactClosure : ...
  nondegenerateResponse : ...
  noZeroResponseEndpoint : ...
```

Then the death paper can prove a conditional theorem: if a metric-resolved branch forces all response channels to vanish, it cannot be an exact closed state.

### 3. The numerical calibration is useful but should be demoted in theorem strength

The radius-selection theorem is mathematical. The Planck-normalized load assumption and observable-universe mass estimates are physical/numerical calibrations. In a publishable version:

- keep `E_partial(R)=2*pi^2*tau_K*R^3` as a proposition/theorem;
- keep the radius-selection law as a theorem;
- make `tau_max=tau_P` a postulate or calibration assumption;
- make the femtometer-scale result a conditional numerical proposition, ideally generated from a reproducible script.

This keeps the mathematical core clean and avoids making empirical inputs look like formal consequences.

### 4. Manyverse currently mixes three layers

The Manyverse draft contains:

1. formal cover theory;
2. reorigin interpretation;
3. CMB-imprint phenomenology.

Only the first layer is close to FPL style. The paper should be reorganized so the formal core is:

```text
node index / branch-generation index
support field or support predicate
positive-cover condition
finite overlap multiplicity
covering lemma
covering-rather-than-packing corollary
```

The reorigin and CMB material should follow afterward as correspondence/postulate/conjecture sections. The current radiation-only closure obstruction should be imported from the death paper, not reproved.

### 5. Manyverse needs sharper definitions before it can be rigorous

Several objects are suggestive but not yet theorem-grade:

- "closure domain";
- "support field";
- "locally finite node set";
- "branch-load threshold";
- "finite overlap multiplicity";
- "reorigin before support becomes inert";
- "radiation/contact support".

The publishable paper should start with a finite or locally finite indexed model and prove the cover lemma in that model. Physical language such as "nothingness", "neighboring radiation bubbles", and "frontier" should be minimized in the formal sections and reserved for interpretation.

### 6. Inflation is currently a mechanism note, not yet a full paper

The inflation draft is valuable because it isolates the S3-only gate. But as written, it depends heavily on postulates and repeats material from the Manyverse paper. To reach publishable shape, it should become a short formal mechanism paper:

```text
external support sector
boundary/contact load sector
internal radiation sector
gate map
radiation-exclusion factorization
clean-branch isolation theorem
pre-radiative necessity theorem
physical correspondence to inflation
```

Slow-roll, CMB transfer, and low-mode residual claims should stay downstream. The paper should not imply that standard inflation phenomenology has been recovered until a separate model supplies horizon/flatness/perturbation arguments.

### 7. Identifications need a uniform firewall

Across all three papers, physical names should enter in a consistent layer:

- "heat death" is an interpretation of zero-response asymptotic degeneracy;
- "Big Bang" is an interpretation of metric-branch release;
- "Manyverse" is an interpretation of a reorigin-covering complex;
- "inflation" is an interpretation of the S3-only pre-radiative gate;
- "CMB imprint" is a conjectural phenomenological test.

Each paper should have an explicit "Physical Correspondence" or "Interpretive Corollaries" section after the formal results.

## Sequence Goals

### Stage 1: Death / Boundary-Load Rebranching

Goal: make this the first publishable cosmology paper.

First-pass progress:

- The manuscript now imports the FPL state-level closure form `T_K(Sigma)=(K,Sigma_cl)`.
- The title and formal theorem spine now foreground metric branch death and finite boundary load rather than Big-Bang language.
- The zero-response obstruction is stated through an explicit thermodynamic obstruction package.
- A reproducible radius-selection script has been added at `../papers/finite-boundary-load-cosmological-rebranching/calculations/radius_selection.py`.

Required changes:

- Continue checking for any remaining uses of the old closure shorthand in surrounding cosmology papers.
- Refine the thermodynamic obstruction package once the thermodynamics paper/Lean interface has canonical names.
- Define active response as a formal predicate or data structure.
- Keep boundary/contact closure and S3 load mathematical.
- Move Big-Bang/rebranching language fully into correspondence corollaries.
- Keep the numerical Planck calibration synchronized with the reproducible computation script.
- Update `claims.md` so every theorem is classified as imported, proved, conditional, postulate, calibration, or interpretation.

Publishable target theorem spine:

```text
Imported exact closure package
Imported thermodynamic zero-response obstruction
Metric-resolved branch definition
Metric death obstruction theorem
Boundary/contact state definition
S3 load theorem
Radius-selection theorem
Efficiency scaling corollary
Planck-load calibration proposition
Physical correspondence: Big-Bang-like branch release
```

### Stage 2: Manyverse Reorigin Covering

Goal: produce a rigorous covering paper that imports the death/rebranching result.

Required changes:

- Import the death obstruction instead of reproving it.
- Define the node/branch/support model before physical narrative.
- Prove the finite cover lemma first.
- Generalize only after the finite case is clean.
- Make "covering rather than packing" a mathematical corollary.
- Move rhythmic recurrence and gate language into a secondary structure section.
- Move CMB-imprint material to a final conjectural/phenomenology section.
- Add a theorem-target table distinguishing formal cover claims from observational conjectures.

Publishable target theorem spine:

```text
Persistent node family
Branch-generation indexing
Support field / active-support predicate
Positive-cover condition
Finite overlap multiplicity
No-null-gap lemma
No-infinite-pile-up lemma
Covering-rather-than-packing corollary
Reorigin interpretation
CMB-imprint conjecture
```

### Stage 3: Inflation As S3 Gate

Goal: turn the inflation note into a formal gate-mechanism paper.

Required changes:

- Avoid duplicating the Manyverse covering setup.
- Define three sectors explicitly: external support, boundary/contact load, internal radiation.
- State radiation exclusion as a factorization/non-inheritance property.
- Prove clean-branch isolation from that property.
- Prove pre-radiative necessity from support admission plus no direct photon inheritance.
- Separate branch-projection efficiency from full gate-ledger efficiency using a precise ledger definition.
- Put inflation terminology in correspondence, not in the primary theorem statements.
- Move CMB and slow-roll comments into "not yet derived" limitations unless a separate model is added.

Publishable target theorem spine:

```text
Imported boundary load
Imported reorigin support setup
Gate sector definitions
Radiation-exclusion property
Clean-branch isolation theorem
Pre-radiative necessity theorem
Gate-ledger efficiency theorem
Physical correspondence: inflation as S3-only gate
Limitations and phenomenology
```

## Lean Roadmap

The Lean sequence should match the paper sequence:

1. `Drk.Papers.Cosmology.BoundaryLoad`
   - S3 volume/load algebra.
   - Radius-selection algebra.
   - Efficiency scaling.
2. `Drk.Papers.Cosmology.ReoriginCover`
   - finite support/cover model.
   - no-null-gap and finite-overlap lemmas.
3. `Drk.Papers.Cosmology.S3Gate`
   - sector maps.
   - radiation-exclusion interface.
   - clean-branch and pre-radiative necessity theorems.

The zero-response obstruction should initially be an imported theorem package from the thermodynamics/FPL layer. CMB-imprint claims should not enter the first Lean pass.
