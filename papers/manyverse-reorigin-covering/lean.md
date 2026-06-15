# Lean Map: Manyverse Reorigin Covering

Planned canonical module:

- `Drk.Papers.Cosmology`
- `Drk.Papers.Cosmology.ReoriginCover`

Possible later interface module:

- `Drk.Papers.Cosmology.S3Gate`
- `Drk.Papers.Cosmology.ManyversePhenomenology`

## First Formal Layer

The first Lean pass should avoid CMB and inflation language and formalize the
covering core:

- finite node index and branch-generation index types;
- support predicate or nonnegative support field on a finite test domain;
- admissible reorigin windows;
- active contributor set at a test point;
- threshold-cover condition;
- finite overlap multiplicity bound;
- normalized overlap weights for finite active contributors;
- global unit-projection theorem, `sum weights = 1`;
- no-null-gap lemma from threshold cover;
- no-infinite-pile-up lemma from finite multiplicity;
- no-fractional-absorption corollary for complete-branch reclosure;
- shared `Gbar_K` corollary for complete branches inside one
  reclosure-invariant class;
- covering-rather-than-packing corollary.

## Gate Interface Layer

After the cover core is stable, add an abstract `S3Gate` interface:

- gate input data from total active support, normalized overlap weights, and
  optional angular overlap data;
- boundary/contact load output;
- optional low-mode boundary anisotropy output;
- photon-isolating field proving or storing `gamma_new = 0` during the gate;
- no direct map from external radiation data to newborn internal photons.

Low-mode projection and CMB transfer should stay as later interface data, not
as core cover theorems.

## Imported Interfaces

Manyverse should import, not reprove, the Stage 1 obstruction package:

```text
metric branch death excluded
-> persistent reorigin is admissible closure response
-> threshold support cover prevents null gaps between reorigin events
-> normalized finite overlap prevents mass loss and double counting
-> non-unit complete-branch projection is rejected
-> fixed reclosure class preserves contact unit, branch load, and Gbar_K
```

The `S^3`-gate interface can initially be an abstract map:

```text
external support data -> boundary/contact load
external angular overlap -> optional low-mode boundary anisotropy
external support data -/-> internal photon data
```

No Lean declarations have been created for this paper yet.
