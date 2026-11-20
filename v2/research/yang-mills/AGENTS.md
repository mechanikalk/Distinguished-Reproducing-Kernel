# Yang--Mills research workspace

All Yang--Mills work belongs in this independent v2 subproject:
`/Users/socrates/projects/physics/fpl/v2/research/yang-mills`.
This includes Lean development, manuscript sources, outputs, experiments,
source snapshots, dependency caches and verification records. The user's
27 October 2026 location instruction supersedes the former sibling location.

Base Lean development on the v2 sources. The checked supplier is the reviewed
DRK baseline and Hilbert--Polya modules in `../hilbert-polya`, within v2.
Keep these compatible sources together and record their v2 provenance.
Use this project's own Lake configuration and `.lake` directory. Do not edit
or build in the supplier, the main v2 `../../Drk` tree, or other active v2
projects while working here. The historical manuscripts outside v2 are
read-only source evidence; revised work stays here.

Before introducing mathematical objects or proofs, trace existing definitions,
theorem signatures and suppliers in docs/reuse-map.md and the upstream snapshot.
Prefer composing existing theorems to recreating their mathematics. The native
half-unit rate is the user's current proposed route to Yang--Mills energy.

upstream/drk-hilbert-polya is a byte-frozen source import, not a second development
tree. Do not edit those files. If an update is needed, make an explicit new
snapshot, record its provenance and rebuild the downstream checks. Keep the
reduced selection baseline and the Hilbert--Polya research layer together; do
not silently substitute the larger exploratory v2 Drk tree.

Retain the actual upstream kernel, carrier, metric and return. Distinguish
the native rate floor, the gap above its ground mode, a geometric Casimir gap,
and a physical Hamiltonian gap. A structure field or theorem argument is an
assumption, even when no custom axiom occurs. Do not fill missing connections
with axioms, sorry, or renamed definitions of the desired conclusion.

Run make check for source integrity, Lean builds and axiom checks. Recompile
the revised manuscript and visually inspect its pages after substantive edits.

