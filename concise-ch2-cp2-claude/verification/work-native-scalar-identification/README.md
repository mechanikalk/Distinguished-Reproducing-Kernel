# Native scalar identification and compact sections

This step continues the full CH²/CP² goal in the separate copy. The preceding
goal turn made verified mathematical progress; its construction and audit
remain unchanged. `NativeScalarIdentification.lean` is the new Mathlib/Drk-free
entrypoint. The original project is not edited or built.

The scalar construction is now connected to the actual companion action:

- Every existing scalar word has a Gaussian integer normal form for arbitrary
  point-group/quarter-turn inputs. The converse is proved for the concrete native
  anti-linear companion, giving an exact ring/star identification of its action
  quotient with Gaussian integers.
- Gaussian rationals act as actual point operators `a Id + b J`. Composition,
  faithfulness, conjugation by reflection, norm scaling and two-sided inverses
  are proved. Finite operator expressions modulo equality of action recover the
  rational field bijectively, and satisfy the least inverse-closure property.
- Maps out of that rational field are determined by their values on the integer
  quotient and preservation of the proved operations. Its unital ring
  endomorphisms are exactly identity and conjugation; fixing its imaginary
  generator selects identity. This classifies maps of this field, not arbitrary
  possible scalar carriers.
- Two phase companions recover coordinate multiplication:
  `-J_delta ∘ J_one = delta Id`. This keeps the anti-linear phase-one companion
  distinct from multiplication by the coordinate imaginary unit.

The separate legacy modules `NativeFullPhaseCoverage` and
`NativeFullCompanionScalars` prove a stronger coverage statement inside the
original complex realization. The Cayley phase `(r-i)/(r+i)` is unit, has a
nonzero recovery denominator, and reconstructs every real `r`. The whole unit
phase family therefore generates every complex scalar operator by finite
addition, negation, composition and proved two-sided inversion. These two
modules retain Mathlib, the fixed complex carrier and the full unit-phase
family. Their `Generated` is a finite operator-generation predicate, not the
earlier execution-datum `Member`. They are not imports of the new entrypoint.

The compact kernel now constructs its section carrier and pairing:

- The exact native `(1+overlap)^3` kernel and arbitrary finite native rows expand
  into ten coefficient functions over the constructed scalar field.
- The original ten rational interior probes and inverse interpolation table are
  checked arithmetically. They recover coefficients and distinguish generated
  sections. Every coefficient vector is represented by ten kernel rows at those
  same probes.
- Finite rows modulo equal kernel response form the section carrier. Its
  coefficient map is a bijection. Addition, scalar action, a positive definite
  reproducing pairing and uniqueness of that pairing are derived without an
  ambient section module or inner product as input.
- For arbitrary functions, the native `Generated` condition is equivalent to
  **global equality** with the polynomial reconstructed from the ten samples.
  Agreement at the ten samples alone does not decide arbitrary-function
  membership.

The phase-history boundary is also explicit: the exact native relation preserves
determinant phase. Two constructed admitted inputs with phases `1` and `-1`
have their own unique outputs but cannot share such a finite history. This does
not rule out a separately defined gauge quotient or global invariant solution.
It does show why generation from the whole phase family is not automatically
generation within one fixed admitted source history.

Remaining work includes selecting the primitive carrier/phase family without
presupposing complex coordinates, reconstructing the noncompact analytic/RKHS
part, and encoding the new foundational geometric results as actual solution
members. The positive finite compact section result does not prove infinite
dimensional completeness, global projective chart gluing, or primitive
whole-datum uniqueness. Lean's Init infrastructure and measured standard axioms
remain. The goal is active and not complete.

`inventory/foundation-obligations.json` records the earlier bounded requirement
inventory and exact source pointers; this checkpoint records the progress since
that inventory. `checkpoint.json` binds strict builds, ownership/axiom
inventories, peer reviews, the original numeric table provenance and preservation
evidence. Generated theorem helpers are included in ownership counts; these are
not counts of independent mathematical claims. The universality package also
has an independent full dependency/axiom-closure audit. No new whole-project
build is claimed.

From the separate copy:

```sh
python3 verification/work-native-scalar-identification/check_entrypoint.py
```

This rehashes the recorded sources/artifacts and checks the entrypoint using its
built imports; it does not rebuild all dependencies.
