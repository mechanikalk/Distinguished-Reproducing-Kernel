# Whole-tree coefficient validity core

The new candidate imports only Init and IncidenceCertificateCore. Its five existing dependencies were copied byte-for-byte and freshly compiled in this directory with pinned Lean4.29.1 and LEAN_PATH restricted to this directory. No Lake, Mathlib path, main build cache, main source, ledger or original checkout was used for writes.

UnitWitness selects one of six signed coordinates. Selection runs the existing finite coefficient checker; an unsuccessful final candidate remains subject to checking. No theorem asserts that arbitrary trees have a unit coordinate. The degenerate join of O with itself is proved to be rejected.

formula and certificate traverse the exact existing IncidenceCertificateCore typed AST. Each atom carries a coefficient claim; every join/meet conjoins both recursively checked children and the current node. formula_meaning proves the recursive AllNodes coverage equivalence. check_sound and all_nodes_of_accepted accept arbitrary core proofs. node_of_formula and all_balanced_of_formula retain direct formula-truth routes for later native-code/member soundness without requiring recovery of a chosen core proof tree.

The four actual add/neg/sub/mul construction aliases have kernel-decide acceptance proofs. There is no manually mirrored recipe syntax. Generic and concrete proofs compile strictly. All70 new owned declarations and all532 declarations across the six freshly compiled modules have empty builtin and memoized axiom sets; no dependency graph node is unresolved. Mathlib is absent from the isolated audit's import inventory. Audit tooling itself imports Lean, separately from the candidate source.

The core proves coefficient claims about every node. Geometric nonzero and whole-tree Valid are separate interpretation results. The underlying complex field, interpretation laws and Nat/kernel foundation are not eliminated, and coefficient formula membership is not direct internal membership of an encoded geometric Valid proposition.

The candidate source/artifact are also copied here for an independent private audit forest. The initial working-directory invocation failure is retained in attempt-cwd/; the corrected strict compile and all audits passed. Only the candidate ConstructionValidityCore source/artifact and this core evidence directory are owned by this work.
