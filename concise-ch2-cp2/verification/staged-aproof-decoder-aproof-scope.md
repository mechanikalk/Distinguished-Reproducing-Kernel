# Exact arithmetic-proof codec checkpoint

`AProofDecoder.lean` supplies only a scratch implementation of the existing eight-tag AProof decoder. The inherited proof type is reused unchanged. The reflexivity, closed-equation, symmetry, transitivity, addition, multiplication, term-instantiation and addition-commutativity constructors retain their exact numerical tags and payloads. The instantiation payload remains `(index, (term, proof))`; equation operands and proof-child order are not rearranged.

Fuel decreases only for recursive AProof children. Every term and equation payload invokes the independently total frozen lower wrapper. In particular, proof code zero decodes through reflexivity to literal zero with a fresh term budget, and instantiation terms may retain arbitrary reference indices. The public wrapper supplies n + 1 itself.

`decodeAProofFuel_eq` quantifies all fuel and code with n < fuel. `decodeAProof_eq` is unconditional Option equality with the inherited decoder for every natural input. Neither statement assumes an encoded example, a closed term, valid proof, successful inference or accepted conclusion. Decoding is not proof checking: a closed proof carrying the false equation 0=1 and a transitivity tree with mismatched middle terms must still decode to those exact syntax trees. The inherited inference stage, which this module does not change or call, decides their rejection later.

Executable dependency audits must find the new total term/equation wrappers and unchanged Nat.unpair, with empty axiom sets. They exclude the inherited decoders, unpair-bound theorems, inferAProof, checkClosed and semantic meanings from computation. The compatibility proofs may retain the old decoder and standard bound-lemma axioms; the module still imports the inherited syntax/Mathlib environment. Nat, syntax, structural recursion and Lean's kernel remain the foundation.

Runtime checks exercise all eight smallest tag codes, a nonzero instantiation index/reference payload, the false closed-equation syntax, the mismatched transitivity syntax, equality to the inherited decoder on every code 0 through 255, and zero private fuel. These are Lean compiler/runtime probes, not a finite substitute for universal equality.

Agent source_mapping independently compared the frozen source with ArithmeticProofChecking.lean:145–186 and passed all eight clauses, payload ordering, independent lower budgets, universal adequacy/unconditional equality, retained inference-invalid syntax, and the absence of a raw-checker/member claim. No reviewer edits or compilation were performed.

NProof, TraceProof/list codecs, all raw-code checkers and ProofMember remain unchanged. No NProof/Trace implementation is included in this checkpoint. Both prior arithmetic-term/equation and formula manifests and every listed artifact were rechecked unchanged before this new manifest was frozen.
