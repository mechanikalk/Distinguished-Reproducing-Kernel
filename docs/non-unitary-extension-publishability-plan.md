# Publishability Plan: Non-Unitary Extension Papers

This plan covers four FPL working papers:

- `papers/measurements-observers/tex/main.tex`
- `papers/hawking-boundary-sector-reduction/tex/main.tex`
- `papers/bell-coupled-experiments/tex/outline.tex`
- `papers/quantum-computing-limits/tex/outline.tex`

The common standard should be the DRK/FPL manuscript style used by the thermodynamics paper: definitions and mathematical statements first, proofs where the current framework is sufficient, then corollaries of correspondence to physical language. Program notes, author-facing warnings, and "theorem target" labels should be removed from the manuscript body or moved into claim/Lean planning files.

## Cross-Paper Strategy

### 1. Establish A Shared Prelude

All four papers depend on the same upstream objects: exact closure, preserved observables, quotient pushforward, faithfulness/non-faithfulness, readable sectors, and marginal-null joint witnesses. The set needs a short common prelude, either repeated compactly in each paper or maintained as a shared section template.

Required common definitions:

- exact DRK/FPL closure and imported branch assumptions;
- preserved observable family;
- quotient induced by preserved observables;
- quotient pushforward of a density;
- faithfulness and non-faithfulness of a preserved quotient;
- sector family and sector weights;
- refinement of a quotient by additional signatures;
- correspondence corollary convention for physical interpretation.

### 2. Convert Outline Language Into Manuscript Language

The following phrases should be removed from final manuscripts:

- "Purpose and firewall";
- "theorem spine";
- "theorem target";
- "proof outline";
- "this paper should";
- "outline-stage";
- author-facing warnings inside the argument.

They should become:

- `Introduction`;
- `Mathematical setup`;
- numbered definitions/propositions/theorems;
- proofs or explicitly named `Conjecture`/`Programmatic Theorem` statements;
- `Physical correspondence` or `Experimental correspondence`;
- `Limitations and open problems`.

### 3. Sort Claims Into Three Classes

Each statement should be marked internally, even if not visibly in the final PDF, as one of:

- **proved now**: follows directly from definitions, quotient pushforward, or elementary algebra;
- **conditional theorem**: publishable if stated with hypotheses;
- **program claim**: should move to open problems or future work.

This avoids overclaiming while preserving the DRK research direction.

### 4. Build In Dependency Order

The recommended publication order is:

1. Measurement and observers.
2. Hawking radiation.
3. Bell/coupled systems.
4. Quantum computing limits.

Measurement should come first because Bell and quantum computing both depend on apparatus-conditioned quotients and readable/amplified records. Hawking is already close and can advance in parallel, but its boundary-sector language becomes cleaner once measurement has stable sector terminology.

## Paper 1: Measurement And Observers

Current state: manuscript-length but still reads like a theorem-oriented note. The paper has the right conceptual core: measurement is apparatus-conditioned irreversible sector reduction with readable sectors, repeatability, and amplification. Its main publishability problem is that too many proofs are labeled as outlines, and the paper still speaks about its own purpose rather than simply making the argument.

### Target Thesis

Measurement is not a primitive observer-induced collapse axiom. It is the structured case of irreversible sector reduction in which apparatus architecture supplies a preserved quotient, a readable sector partition, repeatable readout, and amplification into stable records. Observers access records downstream and do not restore discarded structure.

### Required Structural Rewrite

Recommended final section order:

1. `Introduction`
2. `Imported DRK Quotient Structure`
3. `Apparatus-Conditioned Preserved Quotients`
4. `Readable Sector Families`
5. `Repeatability And Amplification`
6. `Measurement Processes`
7. `Observers As Downstream Record-Access Systems`
8. `Boundary Compression And Detector Profiles`
9. `Sector Weights And The Born-Type Question`
10. `Physical Interpretation And Limits`
11. `Conclusion`

### Proof Work Needed

- Replace the "Canonical apparatus-conditioned preserved-information map" proof outline with a complete quotient-pushforward proof.
- Strengthen the readable-sector theorem by making the stability and repeatability predicates explicit enough that the theorem is not tautological.
- Turn "Measurement as readable amplified reduction" into the main theorem. The proof should show that the three added structures imply stable, sector-labeled, macroscopic records.
- Prove that amplification and observer access cannot restore faithfulness by factorization through the quotient.
- Keep the Born-type weighting statement out of the theorem flow unless it is downgraded to a conjecture or moved to open problems.

### Publishability Risks

- The current paper asserts a framework more than it proves it.
- "Observer non-primacy" is publishable as a corollary only after the measurement theorem is clean.
- Boundary compression is useful but currently under-motivated; it should be introduced as an example/model, not as necessary for all measurement.

### Acceptance Criteria

- No "outline", "firewall", or "theorem target" language remains in the body.
- Every theorem has either a proof or is explicitly labeled as a conjecture/open problem.
- The abstract states one sharp result, not the whole project.
- The paper can be read without knowing the prior non-unitary manuscript in detail.

## Paper 2: Hawking Radiation

Current state: closest to publishable. It already follows the desired proof-first order and keeps the Schwarzschild radius as a correspondence corollary. The main weakness is that the compactness coordinate is introduced as a definition rather than derived, and the thermality/non-faithfulness claims remain mostly formal criteria rather than physically instantiated theorems.

### Target Thesis

On the closure-compatible `CH^2` branch, boundary collapse is first a DRK boundary condition `rho = 1`, producing a boundary-preserved quotient and boundary sector weights. The gravitational radius, horizon, Hawking radiation, thermal form, and information-loss language are downstream correspondence corollaries.

### Required Structural Rewrite

Recommended final section order:

1. `Introduction`
2. `Imported Exact Closure And CH^2 Branch`
3. `Boundary Geometry And The Collapse Radius`
4. `Boundary-Preserved Quotients`
5. `Non-Faithfulness And Exterior Non-Invertibility`
6. `Boundary Sector Weights`
7. `Thermal Sector Laws`
8. `Boundary Compression And Refinement`
9. `Correspondence With Black-Hole Physics`
10. `Comparison With Standard Hawking And Information-Loss Language`
11. `Open Problems`
12. `Conclusion`

### Proof Work Needed

- State clearly that `rho_M(r)^2 = 2GM/(c^2 r)` is a closure-compatible compactness ansatz unless it is derived from FPL.
- Add a theorem showing uniqueness of the collapse radius for monotone compactness coordinates.
- Add a controlled witness model for boundary non-faithfulness: construct two full geometry-field densities with equal boundary pushforward.
- Separate "sector weights exist" from "sector weights are thermal"; thermality needs either a maximum-entropy theorem, a KMS-like condition, or an explicit conditional hypothesis.
- Turn physical postulates into a single `Correspondence Principle` section, followed by corollaries.

### Publishability Risks

- The paper could be read as deriving the Schwarzschild radius because the compactness coordinate already encodes it. The text must be explicit about what is derived and what is imported/identified.
- Hawking radiation requires more than a normalized exponential family. The manuscript can be publishable as a DRK boundary-sector account if it phrases thermality conditionally.
- Information loss should be framed as quotient non-faithfulness, not as a claim that standard unitarity is simply false.

### Acceptance Criteria

- The Schwarzschild radius appears only as a correspondence corollary.
- The compactness coordinate status is unambiguous.
- Non-faithfulness has at least one explicit witness model.
- Thermal form is stated under explicit hypotheses.
- The conclusion separates formal DRK results from physical correspondence.

## Paper 3: Bell, Coupled Systems, And Experimental Verification

Current state: outline-stage. The paper has a promising publishable angle: Bell experiments test the incompleteness of local reduced quotients for setting-conditioned joint sector data. Its risk is interpretive: it must not read like a hidden-variable or superluminal-mechanism paper. The off-path perturbation proposal is interesting but needs much sharper experimental controls before it belongs in the main theorem flow.

### Target Thesis

Bell-type experiments should be formulated as setting-conditioned apparatus quotients of a coupled system. Local subsystem data can be complete for singles while incomplete for joint coincidence sectors. A controlled local-stability/joint-sensitivity signature would be an experimental refinement witness, not a signaling channel and not a hidden-variable reconstruction.

### Required Structural Rewrite

Recommended final section order:

1. `Introduction`
2. `Joint Preserved Information And Local Reductions`
3. `Marginal-Null Witnesses`
4. `Setting-Conditioned Bell Quotients`
5. `Coincidence Sectors And CHSH Weights`
6. `No-Signaling Versus Quotient Completeness`
7. `Experimental Refinement Witnesses`
8. `Off-Path Perturbation Protocol`
9. `Controls, Diagnostics, And Null Results`
10. `Relation To Bell's Theorem`
11. `Conclusion`

### Proof Work Needed

- Prove the marginal-null witness lemma in a finite two-outcome setting.
- State the Bell quotient as a setting-indexed quotient and prove that coincidence weights are pushforward sector weights.
- Replace "Bell correlations indicate non-faithful local reduction" with a factorization theorem: if joint weights do not factor through local reduced quotients, then local reduction is non-faithful for the joint experiment.
- Add a no-signaling theorem: stable local marginals do not imply joint quotient completeness, and joint quotient sensitivity does not imply operational signaling.
- Move the off-path perturbator claim into an experimental proposition with assumptions about beam exclusion, alignment, drift, detector stability, and statistical thresholds.

### Publishability Risks

- Without a no-signaling section, readers will assume the paper is proposing superluminal influence.
- Without a clear relation to Bell's theorem, readers will assume it is a hidden-variable paper.
- The off-path experiment can dominate the paper before the mathematical quotient claim is strong enough.

### Acceptance Criteria

- The paper opens with quotient completeness, not hidden variables.
- A finite marginal-null example is fully worked.
- CHSH notation is standard and separated from DRK-specific interpretation.
- No-signaling is proved or explicitly assumed.
- Experimental claims are conditional and statistically testable.

## Paper 4: Quantum Computing Limits

Current state: outline-stage and shortest of the set. The paper has a good thesis but needs the most development before publication. The publishable version should not claim quantum computers cannot scale. It should identify a quotient-theoretic obstruction class: hardware reductions that are non-faithful relative to logical information cannot be corrected by recovery maps using only preserved syndrome/readout data.

### Target Thesis

Ideal quantum circuits are faithful unitary transformations on logical sectors. Real devices implement them through larger hardware composites with controls, environment, leakage, and readout. Fault tolerance succeeds when preserved syndrome/readout quotients remain logically faithful. Non-faithful hardware quotients define a precise class of unrecoverable hardware-level loss.

### Required Structural Rewrite

Recommended final section order:

1. `Introduction`
2. `Logical Circuits And Hardware Composites`
3. `Preserved Hardware Quotients`
4. `Logical Faithfulness`
5. `Correctability As Factorization Through Preserved Data`
6. `Non-Faithful Hardware Loss`
7. `Marginal-Null Leakage Witnesses`
8. `Accumulation With Circuit Depth`
9. `Relation To Quantum Error Correction`
10. `Experimental Signatures`
11. `Limits And Non-Claims`
12. `Conclusion`

### Proof Work Needed

- Define logical faithfulness as a factorization condition: preserved hardware data determine the logical equivalence class needed for continuation.
- Prove the basic no-recovery theorem: if two logical-relevant histories have identical preserved syndrome/readout but require different continuations, no recovery map on preserved data can correct both.
- Build a finite witness model with logical state, leakage flag, and syndrome map.
- Connect the witness to standard QEC language carefully: correctable channels are those for which the relevant logical information factors through the syndrome/recovery data.
- State the accumulation theorem conditionally; do not claim a universal complexity bound.

### Publishability Risks

- The title may sound stronger than the current theorem supports. Consider "Quotient-Theoretic Obstructions In Quantum Hardware" unless a genuine limits theorem is proved.
- The paper needs contact with standard QEC criteria to be taken seriously.
- Hardware examples must be concrete enough to avoid sounding purely philosophical.

### Acceptance Criteria

- A finite no-recovery theorem is fully proved.
- At least one hardware witness model is explicit.
- The relation to fault tolerance is respectful and technically precise.
- Experimental signatures are tied to measurable data: leakage correlations, syndrome incompleteness, control memory, environment-mediated joint perturbations.
- All "quantum computing limits" claims are conditional on non-faithful preserved hardware quotients.

## Suggested Work Packages

### Package A: Common Formal Core

Create or stabilize the shared definitions used in all four papers. Output:

- a shared LaTeX section template;
- updated claim tables;
- optional Lean skeleton modules for quotient, pushforward, faithfulness, and sector weights.

### Package B: Measurement Manuscript

Promote the measurement paper from theorem-oriented outline to formal manuscript. Output:

- revised `main.tex`;
- updated PDF;
- claim table separating proved, conditional, and future claims.

### Package C: Hawking Strengthening

Keep the proof-first structure, add the compactness-status clarification, non-faithfulness witness, and conditional thermality theorem. Output:

- revised `main.tex`;
- updated PDF;
- claim table distinguishing ansatz, theorem, and correspondence.

### Package D: Bell Manuscript Expansion

Convert the Bell outline into a full paper centered on marginal-null witnesses, setting-conditioned quotients, no-signaling, and experimental refinement. Output:

- rename/copy `outline.tex` to `main.tex` when it becomes manuscript-length;
- updated PDF;
- finite worked example;
- experimental protocol appendix.

### Package E: Quantum Computing Manuscript Expansion

Convert the quantum outline into a paper around the no-recovery theorem for non-faithful hardware quotients. Output:

- rename/copy `outline.tex` to `main.tex` when it becomes manuscript-length;
- updated PDF;
- finite hardware witness model;
- comparison section with standard QEC.

## Recommended Immediate Next Step

Start with the measurement paper. It is the keystone for Bell and quantum computing, and it is close enough that a serious pass can make it read like a formal manuscript. Once measurement has clean definitions for apparatus-conditioned quotients, readable sectors, repeatability, amplification, and observer access, those definitions can be imported by the Bell and quantum papers rather than re-invented.

