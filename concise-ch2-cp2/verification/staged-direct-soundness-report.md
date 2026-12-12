# Direct constructive checker soundness: private checkpoint

The checked draft proves numeric soundness for the unchanged full AProof,
NProof and TraceProof languages directly from the constructive inferencers.
All 12 compiled owned declarations (10 source-written and two generated
proof helpers) exclude Classical.choice and every audited legacy
checker/inference/soundness/comparison route. Their axiom union is exactly
`propext, Quot.sound`; `accepted_iff_infer` and `eval_congr` have empty lists.
No canonical source, main artifact, checker or admission rule was changed.

## Exact scope

- `accepted_iff_infer`: for every TraceProof and NFormula, the actual structural
  tree check succeeds iff its own inference returns that formula. No old-infer
  target occurs in the statement.
- `arithmetic_sound`: all eight AProof constructors, arbitrary terms,
  substitutions and numerical valuations.
- `formula_sound`: all seven NProof constructors, including arbitrary
  quantified bodies, capture-avoiding substitution and universal introduction.
- `trace_sound`: all seven TraceProof constructors and arbitrary nested child
  lists. Bounded checking retains the exact distinct-binder, length B+1 and
  every-child checks. The list induction retains arbitrary starting index.
- `raw_sound`: every raw proof/formula code pair, under actual acceptance and
  an explicit equality identifying the actual decoded formula.
- `raw_acceptance_sound`: every raw code pair, with acceptance as its sole
  hypothesis, yields an existential formula that is exactly the constructive
  decoder's result and is true at every numerical valuation. This removes the
  extra decoding hypothesis by retaining the actual decoded formula in the
  conclusion; it does not prove a designated encoded-formula round trip.

The data and semantics are the existing native syntax, structural checker,
Nat operations and `numberFormula`. This is not a new truth-table model,
a supplied soundness field, or an internal certificate for geometric truth.

## Actual dependency causes

Fresh built-in axiom queries and explicit dependency paths are recorded in
`diagnostic.json`. The relevant paths are proof dependencies, not additional
mathematical assumptions:

1. Existing `ConstructiveWitness.check_encoded` reaches Classical.choice via
   `decode_encoded` → `decodeTraceProof_eq` → `decodeTraceProofFuel_eq` → the
   private `decodeFuel_eq` proof → `Classical.byContradiction`.
   Its old formula round-trip also reaches `funext`/Quot.sound.
2. Existing `accepted_encoded` additionally mentions legacy `inferTraceProof`
   in its conclusion. That definition itself reaches Classical.choice through
   a generated size-decrease proof and `add_pos_iff`/`not_and_or`. Changing only
   this theorem's proof cannot remove the dependency of its unchanged target.
3. A first direct-soundness implementation still reached Classical.choice
   through `number_substituteNFormula` → `Function.update_idem` → a generated
   update proof → `Classical.byContradiction`. The final draft instead proves
   pointwise valuation congruence and exact substitution directly. Shadowed
   and distinct binders are handled separately, with no fresh-register premise
   and no equality between entire updated functions.
4. The bounded case proves only the constructive introduction needed for its
   negative bounded formula. It does not invoke the inherited equivalence
   `number_boundedAt`, whose opposite direction uses classical reasoning.

`arithmetic_sound`, `formula_sound`, `trace_sound`, `check_sound`, `raw_sound`
and `raw_acceptance_sound` now have exactly propext/Quot.sound. This is a
verified removal of Classical.choice from the numeric soundness layer, not
removal of all Lean, Nat, Mathlib-import or geometric foundations.

## Next integration boundary

ProductSolution and CompatibleCertificate currently expose legacy raw-checker
acceptance and call legacy `checkTraceProofCode_sound_number`. They are
unchanged here. Actual ProofMember already stores constructive raw acceptance;
its `proofMember_checked` adapter deliberately returns legacy acceptance.
A future constructive member adapter can expose the stored check directly,
but identifying its designated `encodeNFormula φ` with φ still needs a direct
constructive formula decoder/encoder round-trip.

The next precise codec task is proving full-syntax direct fuelled inverse
lemmas for the existing constructive decoders, starting with formula encoding
and then all TraceProof/list constructors. It must avoid the old decoder
comparison lemmas. Until that is done, encoded witness interfaces retain their
existing three-axiom dependency sets. Existing geometric interpretations and
packet/history theorems also retain their separate model foundations.

## Verification

Warning-strict direct compilation passed against the frozen main compiled
artifacts, read only. No dependency files were copied. `Audit.lean` queried
20 selected foundation endpoints, enumerated every module-owned declaration
including generated helpers, checked all old-checker/round-trip/classical
update exclusions for each, and checked five required semantic routes.
The exhaustive forbidden list includes Classical.choice and sorryAx.
Independent read-only scope/proof review passed at the exact frozen source hash;
its signed JSON is pinned in the manifest.
