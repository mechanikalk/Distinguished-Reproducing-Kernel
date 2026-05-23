# Lean Map: Manyverse Reorigin Covering

Planned canonical module:

- `Drk.Papers.Cosmology`
- `Drk.Papers.Cosmology.ReoriginCover`

Possible later interface module:

- `Drk.Papers.Cosmology.S3Gate`

## First Formal Layer

The first Lean pass should avoid CMB and inflation language and formalize the
covering core:

- finite node index and branch-generation index types;
- support predicate or nonnegative support field on a finite test domain;
- positive-cover condition;
- finite overlap multiplicity bound;
- no-null-gap lemma from positive cover;
- no-infinite-pile-up lemma from finite multiplicity;
- covering-rather-than-packing corollary.

## Imported Interfaces

Manyverse should import, not reprove, the Stage 1 obstruction package:

```text
metric branch death excluded
-> persistent reorigin is admissible closure response
-> support cover prevents null gaps between reorigin events
```

The `S^3`-gate interface can initially be an abstract map:

```text
external support data -> boundary/contact load
external support data -/-> internal photon data
```

No Lean declarations have been created for this paper yet.
