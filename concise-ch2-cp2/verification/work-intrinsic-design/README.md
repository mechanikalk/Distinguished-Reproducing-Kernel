# What positive cubic reproduction forces

[The unconditional theorem](DesignEntry.lean#L40) exhibits one table that passes all of the following checks together.

- Local return, whole comparison, centre roots and separation at the origin hold.
- Some comparison changes under reversal. The geometry has a skew direction and four fixed-scalar readings.
- A positive finite sum reproduces the entire compact cubic. Its intermediate points all lie in the original affine chart. It also works for arbitrary homogeneous endpoints.
- For one generated readout, every finite cutoff reproduces every label exactly.

For this same readout every persistent entry must have **both inputs at the origin**. The table fails [both orbit conditions](../work-intrinsic-extensions/ExtendInput.lean#L47) and fails closure. The [complete statement](DesignEntry.lean#L25) uses the complexification of a [constructed tower over the rationals](../work-field-witness/ConstructedField.lean#L45). There is no field hypothesis on this example.

This locates a gap between two meanings of reproduction. The sum recovers labels by multiplying and adding measurements. The [orbit test](../work-intrinsic-extensions/README.md) requires the same motions to survive all cutoffs. The example excludes deducing this persistence from the listed properties together. It leaves open whether the first orbit condition alone implies the second. It also leaves open whether the full datum forces those conditions or identifies the analytic CH²/CP² pair.

## Two implications on field planes

Here F satisfies the [explicit field interface](../work-field-witness/ClaudeField.lean#L10), including decidable equality, an involution, anisotropy and closure of norms under sums of two norms. Write G(x,y) = (k(x,y),0) with k(x,y) = (1 + x₁ȳ₁ + x₂ȳ₂)³. The [positive sums](DesignChart.lean#L13) start from point evaluations on F × F and allow addition and scaling by a times its conjugate. The [identity](DesignBridge.lean#L23) is

    G(x,y) = (A(z ↦ k(x,z) k(z,y)), 0)     for every x,y.

**Necessity.** The [mixed and second moments](DesignMoment.lean#L32) give different results after the indicated scaling. If the product of the conjugate of one sample coordinate with the other coordinate is fixed, [those evaluations agree](DesignMoment.lean#L56). Decomposing the sum now [witnesses a scalar moved by conjugation](DesignMoment.lean#L91). This forces [asymmetric labels and a weighted skew plane](DesignBridge.lean#L59). Thus the identity involution is excluded. The argument needs no imaginary unit, phase construction or completeness assumption. It does not show that the skew direction has unit weight.

**Sufficiency.** A [single reversed comparison](DesignBridge.lean#L45) satisfying G(G(x,e),G(e,x)) = o supplies a skew square root of −1 by the earlier centre calculation. Every [readout](DesignBridge.lean#L53) contains such a comparison. The [projective formula](ClaudeDesign.lean#L172) uses three coordinate nodes, twelve two-coordinate nodes, and sixteen three-coordinate nodes, with repetitions for weights. Some have zero first coordinate. The [reflection](DesignRotation.lean#L14) with normal (1,2,3) preserves the Hermitian form and sends the first coordinate to (6a − 2b − 3c)/7. [All the nodes](DesignNodes.lean#L67) then have nonzero first coordinate. [Normalizing](DesignChart.lean#L54) puts all samples in the affine chart and transfers the norm of the cube of the first coordinate into the weight. The [resulting identity](DesignMove.lean#L39) allows even the endpoints to lie at infinity. No minimal support claim is needed.

These implications run in different directions with different endpoints. Neither assumes an exhaustive list of geometries. They concern a given cubic on field planes. The [separate selection theorem](../work-intrinsic-extensions/ExtendSelection.lean#L44) starts from an arbitrary comparison function with the joint test.

## Verification and provenance

Three files are unchanged copies of ClaudeDesign.lean, ClaudeReproduce.lean and ClaudeRing.lean in the sibling concise-ch2-cp2-claude/verification/work-claude-reproduction. The [source hashes](foundation-progress.json) record them. Their field and plane imports resolve to the identical sources in the local field witness development. The other seven mathematical modules in this directory add 35 theorems. The [inventory](theorems.json) covers 98 theorem roots including the mathematical probe in ClaudeRing. Tactic implementation code is outside this inventory. All 156 mathematical declarations, including generated declarations, have empty axiom lists.

| Empty-kernel replay | Submitted declarations | Proofs | Additional recursors |
| --- | ---: | ---: | ---: |
| Concrete counterexample | 12,333 | 8,936 | 243 |
| Necessity | 3,217 | 2,398 | 64 |
| Sufficiency | 3,353 | 2,500 | 61 |
| Combined | 12,391 | 8,974 | 242 |

The [replay](DesignReplay.lean) checks two membership proofs for every one of the 8,974 theorems, including the recording rules. One is for the fixed incomplete table. One is conditional on a whole realization. Membership preserves the hypotheses of the recorded proposition. It does not establish those hypotheses or justify the type theory itself.

Ordinary elaboration loads [37 historical family-search modules](forbidden.txt) transitively. The [audit](design-audit.json) rejects their declarations in each of the four proof closures. No Mathlib or Drk modules are loaded. The [historical controls](probes/Scope.log) show the three standard axioms in older results. The independent [checker](proofs/Check.lean) compares the 106 project declarations in the orbit test to its [standalone formulation](proofs/Datum.lean). The [direct](proofs/Direct.log) and [combined](proofs/Design.log) proofs replay without imports, axioms or quotient primitives at trust level zero. The combined replay checks 30,581 declarations including 26,922 proofs.

Run the following from this directory.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B probes/query.py Design.positive_gap --to Design.moved_scalar
python3 -B probes/query.py Design.of_loop --to Design.nodes
python3 -B probes/query.py Design.positive_gap --to ExtensionTest.null_test
```

The first command needs only the proofs directory and the pinned Lean 4.29.1 installation. Set `DESIGN_LEAN_ROOT` to its location if necessary. The second checks both clean build receipts, source hashes, the proof graph and the preceding checkpoint. Add `--rebuild` for a new build and independent replay.
