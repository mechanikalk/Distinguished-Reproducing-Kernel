# Exact quantified-proof codec checkpoint

`NProofDecoder.lean` adds only the scratch seven-tag NProof decoder. The inherited equality-proof, closed-inequality, conjunction, left/right disjunction, existential introduction and universal introduction constructors are retained with their exact numerical tags. The existential payload remains `(index, (witness, (bodyFormula, proof)))`; the universal introduction keeps its register index. Formula bodies are decoded unchanged rather than substituted during parsing.

Only same-type quantified-proof children consume this layer's structural fuel. Arithmetic proofs, equations and formulas use their separately total frozen wrappers; arithmetic terms are handled through those lower wrappers. This preserves the zero-code descent through equality proof → arithmetic reflexivity → literal zero without sharing one exhausted budget across types. The public wrapper supplies n + 1 itself.

The adequate-fuel theorem quantifies every fuel and code with n < fuel; the public theorem gives exact Option equality to the inherited decoder for every natural code without a fuel, closedness, generated-code or accepted-proof premise. Incorrect closed inequalities and existential trees whose proof conclusion mismatches the substituted body remain ordinary decoded syntax. Inference and substitution tests belong to the separate unchanged checker and are not introduced into decoding.

The executable dependency audit requires all four new lower wrappers (AProof, NFormula, Equation and ATerm) and Nat.unpair. It excludes every old decoder, old proof inference/checker, old numerical bound theorem and semantic interpretation. Empty executable axiom sets are distinct from compatibility-proof foundations: equality proofs retain standard axioms through the inherited implementations/bounds, and imports still include the unchanged Mathlib-based syntax environment. Nat, inductive types, recursion and Lean's kernel remain the substrate.

Runtime probes cover all seven smallest tags, nonzero allIntro index, distinct existential index/witness/proof payloads, a deliberately mismatched existential body, a formula retaining a register reference, exact comparison on raw codes 0 through 255, and zero private fuel. These compiler/runtime checks supplement the universal proof rather than restrict its domain.

Agent source_mapping independently reviewed the frozen source and passed all seven tags, complete existsIntro and allIntro payloads, independent lower budgets, universal equality, retained inference-invalid syntax, and the absence of a raw-Trace-checker or ProofMember replacement claim. Review involved no edits or compilation.

TraceProof and child-list decoders, raw numerical checkers and ProofMember remain unchanged. No Trace implementation is included here. All previously frozen arithmetic, formula and arithmetic-proof artifacts were rechecked unchanged before freezing this separate manifest.
