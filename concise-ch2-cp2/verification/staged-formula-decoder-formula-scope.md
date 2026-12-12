# Exact formula codec checkpoint

`FormulaDecoder.lean` adds only a scratch replacement for the existing five-tag formula decoder. The inherited NFormula type and every equality, conjunction, disjunction, negation and existential-register constructor remain unchanged. Binder indices and full body syntax are retained. Reference terms in equality payloads are retained rather than interpreted or required closed.

`decodeNFormulaFuel fuel n` consumes fuel only when recursively decoding a formula child. Its equality branch invokes the frozen, total `decodeEquation` wrapper; that wrapper invokes a separate total arithmetic-term wrapper for each term. Thus code zero can decode through equality → equation → literal zero without a shared fuel budget being exhausted. The public `decodeNFormula n` chooses `n + 1` itself.

The stronger adequacy theorem quantifies every fuel and code with n < fuel. The public compatibility theorem is unconditional Option equality with the inherited decoder for every natural input. It assumes no code generation, closedness, parser success, proof acceptance or semantic truth. All raw naturals already represent syntax under the inherited total codec; preserving the Option interface does not posit malformed tags.

The new executable closures are checked separately from the equality proofs. They must reach the independently total new equation and arithmetic decoders and existing Nat.unpair, while excluding all old decoders, old unpair-bound proofs and semantic interpretations. Compatibility proofs may retain the old decoder's standard axioms. Imports still include Mathlib through unchanged syntax; Nat, inductive types, recursion and Lean's kernel remain the foundation.

Runtime probes exercise each of the five tags, a nonzero register binder, a reference-containing equation, comparison with the inherited formula decoder on all codes 0 through 127, and deliberate zero private fuel. These execute Lean's compiler/runtime and complement the universal proof rather than establish correctness by finite testing.

No arithmetic-proof, quantified-proof or Trace-proof numeric decoder is changed here; no raw numerical checker or ProofMember definition is replaced. Logical operators remain the inherited syntactic constructors with their existing semantic interpretation elsewhere. This is a codec implementation/equivalence result, not a derivation of global logical semantics.

Agent source_mapping independently reviewed the frozen source: all five tags and binder/reference payloads, safe zero-code path, independent equation budget, universal adequacy and arbitrary-input equality, absence of a fragment/closedness/acceptance premise, and no raw-checker/member overclaim. Review passed without edits or compilation. The ArithmeticDecoder manifest and all prior listed evidence bytes were rechecked unchanged before this separate formula manifest was frozen.
