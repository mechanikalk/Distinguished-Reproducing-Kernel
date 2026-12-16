# Next proof: checked certificates imply whole-tree geometric validity

Recommendation only. No Lean source, main audit, cache or ledger was modified. This is a proposed next increment after the current 111-source checkpoint, not a completed theorem.

## The concrete missing proposition

`ProjectiveConstruction.lean:105` defines `Construction.Valid` recursively: every atom is nonzero, and every join or meet requires both children to be valid plus its own evaluated cross product to be nonzero. Endpoint coordinates alone do not establish this proposition.

Currently `ProjectiveConstruction.lean:226`, `:231`, `:236`, and `:241` prove validity of addition, negation, subtraction and multiplication by expanded coordinate simplification. `IncidenceCoordinates.lean:165` explicitly keeps nondegeneracy separate: `addition_certified` and `multiplication_certified` combine accepted output-coefficient certificates with the pre-existing `add_valid`/`mul_valid` proofs. This supplies a precise proof obligation whose geometric content has not yet been obtained from the coefficient checker.

The proposed target is: an accepted finite collection of signed-coefficient identities, covering every node of the literal typed recipe, entails the entire existing `Valid (coordinates x y) recipe` proposition for arbitrary complex inputs x,y. Prove it for all four existing recipes without changing their syntax, public domains, or intermediate-node requirements.

## Why this looks tractable

The existing Init-only `IncidenceCertificateCore` already provides the symbolic cross product (`:168`), recursive recipe evaluation (`:185`), symbolic frame (`:227`), signed-coordinate equality formulas/certificates (`:243`), and truth-to-balanced-equality soundness (`:281`). `IncidenceCoordinates.construction_meaning` (`:95`) already identifies symbolic evaluation with the actual geometry at every join and meet, not only at the final output. `value_of_balanced` (`:110`) turns the checked signed identity into complex equality.

A read-only, manually mirrored Python polynomial probe normalized every distinct subterm of the four current recipes. It found a constant +1 or -1 coordinate at all 18 addition, 17 negation, 24 subtraction and 25 multiplication distinct nodes, including leaves. This is a feasibility observation, not a Lean proof or an independently parsed AST equivalence. Lean must re-establish it through actual core syntax and kernel-checked acceptance. Repeated occurrences still require coverage: sharing a certificate is acceptable only with a proved traversal that covers every occurrence in `Valid`.

## Proposed proof construction

1. In a new Init/local-core module, define a certificate tree aligned with the typed construction. Each node records one of its three coordinates, a sign, and a coefficient certificate equating that coordinate with +1 or -1. Both child certificates are mandatory for every join and meet. A structurally recursive checker must reject missing children or shape mismatches. Alternatively, a finite DAG representation is acceptable only with an explicit full-tree coverage theorem.
2. Build the node's equality formula from its actual symbolic evaluation and use the existing signed-coefficient checker. Prove a generic theorem from accepted node certificates to the conjunction of all node coefficient equalities. Keep a theorem from formula truth as well, so an arbitrary accepted inherited code need not decode to one selected concrete proof tree.
3. In the existing scalar bridge, prove recursively that these equalities imply every node is nonzero: a selected coordinate equals +1 or -1, so the vector cannot be zero. Combine child conclusions exactly according to `Construction.Valid`; no assumed `Valid` premise and no appeal to the old `add_valid`, `neg_valid`, `sub_valid`, or `mul_valid` proofs may discharge this theorem.
4. Compute certificate acceptance for the four literal recipes. Use `construction_meaning` and existing exact-syntax identifications to obtain full geometric `Valid`, then transfer through `ProjectiveArithmetic.valid_representatives` (`:88`) to arbitrary finite nonzero homogeneous representatives. The `CarriedArithmetic.construction_transport` theorem (`:86`) can then give the same every-node validity in actual carried frames; `state_arithmetic_valid` (`:213`) is the existing consumer to compare.
5. Verify the new proof routes use accepted per-node coefficient truth and the generic bridge, with all four old coordinate-simplification validity helpers forbidden in those closures. Require all core-owned builtin/memoized axioms empty and no Mathlib imports in the new finite core. Record the scalar bridge's actual remaining axiom dependencies separately.

There is an import-cycle constraint: `ProjectiveConstruction` is below `IncidenceCoordinates`, so it cannot import a validity theorem proved above the coordinate bridge. Initially add certificate-derived validity endpoints at the bridge layer and preserve the old low-level validity declarations as independently audited compatibility helpers. Route selected higher consumers through the new endpoints only in a later reviewed change. A source split, if eventually needed, must not be confused with the validity proof itself.

## Exact internalization boundary

Accepted coefficient/nonzero-coordinate formulas whose external soundness theorem implies geometric `Valid` are useful progress. They are not automatically a directly encoded internal geometric `Valid` formula.

`IncidenceSolution.lean:35` currently stores a coefficient conjunction, translates it to native syntax (`:41`), and obtains `ProofMember` for that native formula (`:182`). An analogous new member may store the per-node coefficient conjunction. From that member, checked soundness can yield the whole geometric `Valid` proposition through the external scalar bridge. The honest theorem would be **membership of coefficient formulas entails geometric validity**, not **the geometric Valid proposition itself is already a native ProofMember**.

Direct membership of the entire geometric claim requires a separate explicit encoding of that claim, a proved relationship between its encoded meaning and the recursive geometric `Valid` predicate, and the applicable scalar/domain representation. Those obligations remain open unless separately implemented and audited. Do not mark a whole internal geometric assertion proved merely because all its coefficient certificates are members.

The complex field, signed-subtraction interpretation, nontrivial scalar unit, calibrated frame and existing Nat/kernel substrate remain. In particular, `value_of_balanced` uses complex additive laws and the supplied `PolynomialSemanticsCore.Interpretation`; this project does not yet derive those semantic laws from the datum. This milestone derives a previously separate geometric validity proof from accepted finite data while retaining that boundary explicitly. It neither reconstructs the field nor completes the axiom-free goal.
