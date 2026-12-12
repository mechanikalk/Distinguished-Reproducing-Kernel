# CH²/CP² source proposition ledger

This is the source-coverage ledger for the separate concise copy. It inventories the complete theorem, proposition, lemma and corollary environments in the two targets below, together with their definitions. It does not promote a manuscript proof or the historical word “checked” into a Lean proof.

| Source | Exact file | Definitions | Assertions |
| --- | --- | ---: | ---: |
| `CDI` | `algebraic/compact-dual-invariants/tex/main.tex` (1–10381) | 106 | 194 |
| `FPL` | `papers/no-free-parameters/revisions/2026-10-19-fixed-point-law/main.tex` (1–1536) | 1 | 4 |

**Total: 198 asserted results and 107 definitions.** The [machine-readable ledger](../provenance/compact-dual-source-ledger.json) contains all 305 exact environment spans, full statement text, stable IDs, source labels when present, source hashes, and all 33 UHC/application-dashboard rows. CDI has no environment labels, so its stable IDs use section, kind and title; the unlabelled FPL lemma uses its subject. Line numbers are locators, not identities.

`definition` and `claimed` describe the manuscript. `proved-in-concise` applies only to an explicitly mapped component or whole named assertion below. `open-to-map` means exact correspondence, including every assumption and domain, remains unaudited; it does not assert that a supporting imported theorem is absent. No complete manuscript assertion is marked discharged merely because a related concise theorem exists. `mapped-awaiting-verification` records an exact located correspondence with a written concise theorem whose full build/axiom audit is still pending. Build verification is recorded separately. Source-facing Lean proof coverage and internal `SolutionMembership.ProofMember` certification are separate statuses; a Lean identity alone is not an accepted arithmetic certificate.

## Fixed-point-law target

| Stable ID | Lines | Source claim and present concise coverage |
| --- | --- | --- |
| `FPL:def:admission` | 142–157 | Admission and reproductive branch. **definition**: admission/prior-event and reproductive-branch clauses. Exact correspondence with the selected full specification remains **open-to-map**. |
| `FPL:thm:selection` | 291–297 | Four-family selection. **proved-in-concise** in full: `FourFamilySelection.real_admitted_empty`, `quaternionic_admitted_empty` and `octonionic_admitted_empty` retain all source profiles, dimension ranges and common positive-measure returns. `ChartAdmission.complex_chart_admission_iff` proves the complex equivalence on actual compact-chart/noncompact-ball carriers, retaining unit-anchor and same-generator trace conditions. Chart preservation is derived in the constructed witness. Full build and axiom audit passed. |
| `FPL:prop:return` | 609–622 | Exact kernel and state return. **claimed / open-to-map** as a whole. `Geometry.exact_return` covers exact kernel/renewed admission; `Geometry.compact_section_return` covers actual compact section transport; `LogicTransport.next_frame` with admission preservation supplies the actual successor-frame reconstruction. The two-sign Hilbert completion, unique unitary extension and exact section-space conventions still need mapping. |
| `FPL:thm:recursive-realization` | 672–689 | Exact recursive realization. **claimed / open-to-map** as a whole. `Geometry.canonical_certificate` contains branch/history proofs; `Geometry.recursive_geometry` supplies recursive generator/response identities. `SolutionMembership.proofMember_four_returns` covers certificate packets. Map the complete all-power formula and completed-content extension separately. |
| `FPL:nonsingularity-from-the-trace-shifted-quadratic:lemma:nonsingularity-from-the-trace-shifted-quadratic` | 1400–1403 | Nonsingularity from the trace-shifted quadratic. **proved-in-concise**: the exact arbitrary-complex-matrix statement is now `Selection.nonsingular_of_trace_shifted_quadratic`, supplied by `QuadraticCommutatorSelection.det_ne_zero_of_shifted_quadratic`. Full compilation and axiom audit passed; see `verification/concise-audit.json`. `Selection.inverse_of_trace_shifted_quadratic` gives a two-sided inverse; `Selection.pair_carrier_exhaustion` maps the following pair-carrier consequence. |

The manuscript also states substantial mathematics outside theorem environments: signed section carriers (390–537), reproducing measures (538–566), Hamiltonians and spectra (721–786), coherent overlaps and covariance (787–868), comparison metrics (869–981), volume/curvature/measures (982–1032), phase connection (1033–1077), and monomial integral normalization (1172–1197). The analytic ranges have now received the separate equation/prose pass below; other prose assertions still require scope review before “all propositions” is a complete claim.

## Compact-dual invariant families

The family rows below are an inventory, not whole-family proof claims. 33 exact CDI assertions have checked source-facing correspondences marked **proved-in-concise**, including the diagonal-packet, pair/projection, five exterior-packet assertions and general exterior/polar corollary below. The remaining 161 CDI assertions remain **open-to-map**. Counts are asserted theorem/proposition/lemma/corollary environments, with definitions shown separately. The JSON provides each statement’s stable ID and exact lines; these rows group them without dropping any environment.

| Family / source section | Lines | Assertions | Definitions |
| --- | --- | ---: | ---: |
| The Compact-Dual Pair | 185–253 | 2 | 2 |
| Signed Affine Kernel Calculus | 254–388 | 2 | 3 |
| Signed Curvature Tensor | 389–726 | 6 | 1 |
| Signed Geodesic-Polar Jacobian | 727–965 | 4 | 2 |
| Signed Diagonal Shell Fibers | 966–1184 | 5 | 3 |
| Normalized Kernel Contrasts | 1185–1318 | 3 | 1 |
| Signed Kernel-Weight Tower | 1319–1502 | 4 | 3 |
| Signed Kernel Automorphy Cocycle | 1503–1765 | 6 | 1 |
| Signed Tautological Connection | 1766–2055 | 4 | 3 |
| Signed Radial Casimir Operator | 2056–2292 | 3 | 2 |
| Signed Zonal Band Kernels | 2293–2463 | 5 | 1 |
| Zonal Band Polynomial Algebra | 2464–2686 | 6 | 0 |
| Signed Triangle and Phase Calculus | 2687–2836 | 3 | 3 |
| Signed Closed Kernel Cycles | 2837–3062 | 4 | 2 |
| Trace Projector Packets | 3063–3330 | 4 | 3 |
| Signed Moment-Map Packets | 3331–3557 | 4 | 2 |
| Compact-Dual Cross-Ratios | 3558–3632 | 2 | 2 |
| Antiunitary Phase Reversal | 3633–3838 | 5 | 2 |
| Signed Polarity and Bisectors | 3839–4047 | 5 | 5 |
| Signed Point-Line Projection Residuals | 4048–4258 | 3 | 3 |
| Exterior-Power Line Packets | 4259–4466 | 6 | 3 |
| Signed Cross-Pole and Volume Packets | 4467–4726 | 5 | 3 |
| Line and Pencil Cross-Ratio Packets | 4727–4918 | 4 | 4 |
| Shared-Determinant Group | 4919–5023 | 2 | 2 |
| Conjugation Parity of the Rank Pair | 5024–5162 | 3 | 2 |
| K-Types and Representation-Depth Nodes | 5163–5412 | 8 | 6 |
| Scalar Compact Bands and Casimir Labels | 5413–5584 | 4 | 2 |
| Stabilizer Branching of Scalar Bands | 5585–5756 | 4 | 0 |
| Contragredient Node Duality | 5757–6003 | 7 | 1 |
| Rank-Two Frame Hilbert Kernels | 6004–6218 | 4 | 3 |
| Stable Gram Packets | 6219–6322 | 3 | 2 |
| Diagonal Gram Normalization | 6323–6584 | 5 | 3 |
| Schur Residuals and Packet Extension | 6585–6859 | 5 | 2 |
| Cofactor Dual Packets | 6860–7104 | 5 | 2 |
| Finite Hermitian Kernel Operators | 7105–7286 | 5 | 3 |
| Rank-Three Characteristic Cubic Packets | 7287–7614 | 6 | 2 |
| Newton Trace--Minor Closure | 7615–7788 | 5 | 1 |
| Low-Rank Packet Classification | 7789–8076 | 9 | 2 |
| Degeneration Strata | 8077–8251 | 6 | 3 |
| One-Sided Noncompact Invariants | 8252–8475 | 5 | 2 |
| Self-Dual Radial Locus | 8476–8539 | 2 | 2 |
| Finite Hermitian Variant | 8540–8675 | 1 | 1 |
| Denominator residual nodes | 8683–8742 | 1 | 2 |
| Band-collapse nodes | 8743–8807 | 2 | 3 |
| Representation-depth nodes | 8808–8855 | 1 | 1 |
| Stable Node Operations | 8856–9044 | 6 | 5 |

The late CDI “Audit Against the Separate Calculi” (9045–9551), “Invariant Ledger” (9552–10235), and conclusion (10236 onward) repeat and organize claims without new named theorem environments. Their displays are now included in the complete display pass below, with selected additional prose claims. The 198-result count still counts named assertion environments only.

### Seven exact algebraic correspondences with completed audits

All seven rows have full correspondences for the named source assertions and are **proved-in-concise** after the full build, signature and axiom audit. `HC` below denotes `Concise.HermitianCycles` in [HermitianCycles.lean](../Concise/HermitianCycles.lean); `CC` denotes `Concise.ClosedCycles` in [ClosedCycles.lean](../Concise/ClosedCycles.lean); `GT` denotes `Concise.GramTriangle` in [GramTriangle.lean](../Concise/GramTriangle.lean). The JSON records the full declaration names, exact source dependencies, retained assumptions, supporting declarations and verification targets.

| Stable ID | Source lines | Complete correspondence and retained scope |
| --- | --- | --- |
| `CDI:signed-triangle-and-phase-calculus:theorem:signed-three-point-gram-identity` | 2730–2745 | `GT.signed_three_point_gram_identity` supplies both the conjugate-sum and real-part formulas. Its Gram matrix uses the actual `Matrix.det`, and its pair modulus uses the source norm-square numerator. Only the three nonzero diagonal values are assumed; off-diagonal entries and the determinant may vanish. The affine matrix, modulus and normalization are explicitly identified. |
| `CDI:signed-closed-kernel-cycles:proposition:first-cycle-cases` | 2867–2876 | `CC.first_cycle_pair` and `CC.first_cycle_triangle` supply both equalities. The pair uses the norm-square numerator; the triangle is the unsigned cyclic numerator divided by all three diagonals. Both retain the source's closed-cycle domain. |
| `CDI:signed-closed-kernel-cycles:proposition:diagonal-projective-descent` | 2902–2916 | `CC.diagonal_projective_descent` proves the complete product identity for every `m≥2`, using `finRotate m` for the last-to-first cyclic successor. All adjacent pairings, diagonals and representative scales remain nonzero; `CC.closedCycle_rescaled_domain` proves preservation of the legal domain. The earlier three-point-only result is not used as the whole-statement supplier. |
| `CDI:compact-dual-cross-ratios:proposition:projective-cancellation` | 3575–3587 | `HC.projective_cancellation_entries` proves the unrestricted four-entry scalar identity, so arbitrary Hermitian dimensions and signatures are covered. It retains the nonzero denominator and four nonzero representative scales, with no numerator-nonvanishing assumption. `HC.projective_cancellation` derives the actual signed-carrier specialization. |
| `CDI:antiunitary-phase-reversal:proposition:closed-cycles-are-conjugated` | 3705–3721 | `CC.closed_cycles_conjugated` proves exact conjugation for every legal `m≥2`; `CC.closed_cycle_phase_reversal` proves the argument clause in `Real.Angle`, exactly modulo `2π`. The transformed domain and nonzero cycle value are proved, rather than silently obtained from totalized division or an assigned argument at zero. |
| `CDI:antiunitary-phase-reversal:corollary:triangle-phase-reversal` | 3750–3763 | `HC.triangle_phase_reversal` supplies the identity; `HC.triangle_phase_orbit_range` supplies the actual range over all simultaneous iterates of the same antiunitary on all three points. Every iterate has value `Ω` or its conjugate, and iterates zero and one realize the listed values. `HC.antiunitary_triangle_iterate_domain` preserves the initial nonzero-diagonal domain at every iterate. No involutivity is assumed. |
| `CDI:antiunitary-phase-reversal:proposition:cross-ratios-are-conjugated` | 3772–3781 | `HC.crossRatios_conjugated` proves the signed cross-ratio identity in the exact `H₁₃H₂₄/(H₁₄H₂₃)` ordering. The source denominator remains nonzero under the antiunitary; neither a nonzero numerator nor nonzero self-pairings are added. |

The signed model is the concrete rank-three form `diag(1,ε,ε)`, linear in its first slot. `HC.affine_pairing` identifies its restriction to `(1,u)` with the source's `Bε(u,v)=1+ε⟨u,v⟩`; `HC.omega_affine`, `HC.crossRatio_affine` and `CC.closedCycle_affine` identify the corresponding normalized invariants. Thus these are statements about the specified pairings, not assertions for an arbitrary unspecified kernel. Antiunitaries are conjugate-linear bijections preserving the conjugated signed form, and `HC.coordinateConjugation` constructs one on each face. Acting on homogeneous representatives avoids assuming that an arbitrary antiunitary globally preserves the chosen affine chart.

The triangle orbit is exactly the displayed unordered set `{Ω, conjugate(Ω)}`. Its two listed values may coincide when `Ω` is real; no cardinality-two assertion is inferred from the source's phrase “two-point orbit.” Closed-cycle phase reversal uses angles modulo `2π`, not the false unrestricted principal-argument identity on the negative real axis. All seven mappings retain the source domains despite algebraic proofs that may extend to some zero values under Lean's totalized division.

**Verification:** `make check` passed for all three modules as part of the complete concise entry. It checked signatures, transitive axiom sets, every module-owned declaration (including private/generated declarations), and original/copy source hashes. The report is [verification/concise-audit.json](../verification/concise-audit.json), with signatures in [concise-signatures.txt](../verification/concise-signatures.txt). The JSON ledger records exact source and report hashes and each source-facing theorem’s axiom dependencies. These geometric proofs retain `Classical.choice`, `Quot.sound` and `propext`; this verified status does not mean axiom elimination.

**Internal solution membership:** all seven whole geometric assertions remain **not-certified** as `SolutionMembership.ProofMember`. The projective-cancellation proof now uses a checked internal component: `ProductSolution` certifies the exact numerator/denominator factor permutations and preserves that joint packet in the actual solution history. Its soundness bridge now interprets the supplied formula in the projective quotient using constructed incidence multiplication, then reads out the factorizations used by the source-facing theorem. Complex field comparison proofs, nonzero domains and their geometric interpretation remain external; the complete projective statement is not thereby internally encoded. The other rows likewise do not discharge their surrounding definitions or global Lie/projective identifications.

### Three diagonal-packet correspondences with completed audits

The following whole named assertions are **proved-in-concise** in [DiagonalPackets.lean](../Concise/DiagonalPackets.lean), under namespace `Concise.DiagonalPackets`. Its arbitrary-label matrix theorems include the source's normalized Gram matrices. They use the actual entry relation `G'ij = ai conjugate(aj) Gij`; no compatibility or stability conclusion is assumed.

| Stable ID | Source lines | Complete correspondence |
| --- | --- | --- |
| `CDI:signed-triangle-and-phase-calculus:proposition:diagonal-rescaling-preserves-cyclic-phase` | 2809–2821 | `diagonal_rescaling_preserves_cyclic_phase` proves equality of arguments of the **unnormalized** cyclic entry products. `cyclicProduct_diagonal_factor` computes the factor `normSq(ai aj ak)`, and `diagonal_factor_positive` proves it positive from nonzero scales. |
| `CDI:compact-dual-cross-ratios:proposition:cross-ratio-compatibility-under-diagonal-equivalence` | 3614–3625 | `cross_ratio_compatibility` substitutes the full matrix relation into `HC.projective_cancellation_entries`, retaining the exact `G13 G24/(G14 G23)` ordering, nonzero scales and nonzero denominator. The numerator may vanish. |
| `CDI:stable-gram-packets:proposition:cyclic-phase-compatibility` | 6298–6306 | `cyclic_phase_compatibility` proves phase agreement for every legal triple of any diagonally related matrix pair; `cyclic_phase_class_compatibility` exports equality in `Real.Angle`. This stronger theorem supplies the stable-packet implication independently of its S5 assumption. The other stability conditions remain separate obligations. |

The phase theorems retain a nonzero cyclic product, equivalent to three nonzero entries, and `phaseDomain_diagonal` proves this domain is preserved. This makes the inherited geometric phase convention explicit rather than assigning a geometric phase to zero. `crossRatioDomain_diagonal` similarly proves the transformed denominator nonzero. No diagonal quotient is introduced into the cyclic product.

Full build, signatures and axiom verification passed in [concise-audit.json](../verification/concise-audit.json). All three whole geometric statements remain **not-certified** as internal `SolutionMembership.ProofMember`. Cross-ratio compatibility now uses the same internally certified factor component and external semantic bridge as projective cancellation; the phase statements have no corresponding internal certificates yet.

### Three pair/projection correspondences with completed audits

The following named assertions have complete source-facing mappings in [QuadranceSpread.lean](../Concise/QuadranceSpread.lean), under `Concise.QuadranceSpread`. They are **proved-in-concise** after the full build, signature and exhaustive declaration/axiom audit. The ledger records the exact current source and report hashes.

| Stable ID | Source lines | Complete correspondence and domain |
| --- | --- | --- |
| `CDI:antiunitary-phase-reversal:proposition:pair-invariants-are-fixed` | 3659–3671 | `pairEta_antiunitary` fixes the pair modulus with both self-pairings nonzero; `pairDomain_antiunitary` preserves this domain. `determinant_expression_antiunitary` covers determinants of any finite size whose entries are fixed functions only of the diagonal pairings and reverse-pair products. The determinant need not be nonzero, and its clause adds no nonnull-diagonal assumption. |
| `CDI:signed-point-line-projection-residuals:proposition:projection-and-residual-norm` | 4081–4100 | `projection_and_residual_norm` supplies incidence, the residual norm `Δ(x,p)/h(p,p)`, and the mixed-norm equality. Only the inherited condition `h(p,p)≠0` is required. `pair_product` identifies the reverse-pair numerator with the source norm square, and `gramDet2_eq_det` identifies the actual Gram determinant. |
| `CDI:signed-point-line-projection-residuals:proposition:projection-quadrance-identity` | 4143–4159 | `projection_quadrance_identity` supplies both equations. It retains nonzero self-pairings of `x`, `p`, and the projected vector; the last condition already excludes a zero projected vector. `quadrance_eq_one_sub_pairEta` and `pointLineSpread_eq_pairEta` identify the constructed retained/discarded norm readouts with exactly the source `q=1−η` and `s=η`. |

These proofs use the actual first-slot-linear form `diag(1,ε,ε)` and preserve the indefinite domains. The antiunitary comparison uses homogeneous representatives and their literal images. The affine bridge identifies `h(s(u),s(v))` with `B(u,v)`; it does not assume that an arbitrary antiunitary preserves an affine chart or that raw pair factors stay fixed after a further chart renormalization. A determinant entry expression may use only the stated packet atoms; an additional geometric quotient still requires its legal denominator domain. No cyclic triple-product invariance is inferred.

All three whole assertions remain **not-certified** as internal `SolutionMembership.ProofMember`. Complex field/module laws and their signed geometric interpretation remain part of the existing substrate. The quadrance and spread laws are derived from the constructed projection, rather than supplied as assumptions.

The whole compact-distance/noncompact-residual corollary at CDI4189–4210
is **proved-in-concise** in `CompactDistance`, with twelve audited components.
The compact distance is an explicitly constructed unit-phase projective
quotient metric with range `[0, π/2]`, `cos²(distance) = overlap`, and the
natural quotient topology. The actual polar-line `Metric.infDist` is attained,
including zero projection, and its sine-square equals the derived spread in
complex scalars. The noncompact residual and both-sign retained-norm/actual
Gram determinant clauses preserve exactly the two nonnull input conditions.
The latter norm reductions consume the finite projection certificate.

The full combined build, signatures, exhaustive ownership/axiom audit and
required/forbidden dependency routes passed. The substantive constructive
metric presentation and undoubled local convention are recorded in
`verification/integration-compact-distance-source-scope.md`. Equality with the
independently printed Riemannian tensor or doubled radial metric is a separate
stronger claim. The full metric-readout proposition at CDI300–310 is separately
proved in `SignedMetricReadout` for the explicit projective metric presentations.
Neither whole geometric assertion has an internal certificate.

### Complete signed affine metric readout

CDI300–310 is **proved-in-concise** by
`SignedMetricReadout.metric_readout`, with eight scoped components: both affine
readouts, the compact branch, noncompact nonnegativity and branch uniqueness,
both natural-topology identities, and compact affine-chart injectivity.
The compact clause covers every affine point and uses the undoubled distance
in `[0,pi/2]`. The noncompact clause retains exactly both strict ball guards and
the factor-two hyperbolic distance. Both equations retain the full complex
signed-denominator quotient, including zero compact overlap.

The actual compact and positive-ray metric laws are proved, with no assumed
metric readout. The noncompact ball chart is globally bijective and a
homeomorphism; its metric topology equals both the independently defined
positive-vector quotient and ambient full-projective subtype topologies.
The precise constructive source presentation is recorded in
`verification/integration-signed-metric-source-scope.md`. Independent
Riemannian tensor/path-length identification, manuscript-wide compact radial
scale consistency and a whole internal `ProofMember` certificate remain
separate. Scalar/module and real-analytic foundations are retained.

### Five exterior-geometry correspondences with completed audits

The following whole contextual assertions are **proved-in-concise** in [ExteriorGeometry.lean](../Concise/ExteriorGeometry.lean), namespace `Concise.ExteriorGeometry` (`EG`). They use the actual exterior square, its unique induced sesquilinear form, and the first-slot-linear signed carrier `diag(1,ε,ε)` from CDI3845–3866. The exterior pairing and line-packet definitions at4267–4279 and4297–4318 remain explicit dependencies.

| Stable ID suffix under `CDI:exterior-power-line-packets:proposition:` | Source lines | Whole correspondence and retained domain |
| --- | --- | --- |
| `exterior-determinant-identity` | 4281–4289 | `EG.exterior_determinant_identity` proves the actual wedge self-pairing equals the two-point Gram determinant with the source norm-square term. It specializes to the source nonzero vectors and also handles zero/dependent inputs without an added nonnull premise. |
| `projective-descent-of-line-pair-modulus` | 4320–4324 | `EG.exteriorEta_span_invariant` and `EG.exteriorEta_projective_subspace_invariant` start from equal represented spans or equal actual projective subspaces. Nonzero proportional wedges are derived; basis-change coefficients are not assumed. Both compared line packets retain their two nonzero self Gram minors, hence independent spanning pairs. |
| `mixed-determinant-formula` | 4343–4354 | `EG.mixed_determinant_formula` proves the exact mixed identity for all four vectors. `EG.exteriorEta_minor_formula` supplies the rational-minor consequence on the inherited line-pair domain. The signed denominator is preserved. |
| `unitary-covariance-of-exterior-packets` | 4360–4371 | `EG.exteriorHermitian_map` uses the actual `exteriorPower.map` and proves covariance for **all** exterior vectors from a complex-linear map preserving `h`. `EG.exterior_packet_map` preserves the legal domain, modulus and `q=1−η`; actual quotient descent supplies the projective interpretation. |
| `three-point-vertex-exterior-formula` | 4401–4422 | `EG.vertex_exterior_formula` gives the exact numerator `normSq(h12 h23−a2 h13)` and denominator `Δ12 Δ23`. Its two nonzero side-minor conditions are inherited from the defined line-pair modulus. The source nondegenerate-packet context is retained; no implication from full three-by-three Gram nondegeneracy alone to nonzero side minors is asserted. |

The complete umbrella build, signatures, public axiom queries and exhaustive module-ownership audit passed. These five whole source correspondences are marked proved, with current proof/source/report hashes in the JSON ledger. Their proofs retain only the audited declared axioms `Classical.choice`, `Quot.sound` and `propext`. All five complete assertions remain **not-certified** as internal `SolutionMembership.ProofMember`.

**General exterior/polar correspondence:** CDI4447–4452 is **proved-in-concise** in [ArbitraryHermitianGeometry.lean](../Concise/ArbitraryHermitianGeometry.lean). The theorem covers every nondegenerate three-dimensional complex Hermitian carrier, every nonzero actual volume form, and actual projective exterior/polar rays with nonzero self-pairings. Gram invertibility is derived from intrinsic nondegeneracy. The induced form and projective modulus are basis-independent; the projective pole map is basis- and volume-independent. Equal represented projective subspaces give equal line-pair moduli without assumed change-of-basis coefficients. Projection incidence and uniqueness are proved, and the quotient spread agrees with the actual projected norm. The eight scalar and fifteen signed actual-object components are retained alongside seven general components. The full source/report hashes and compiled locators passed the ledger check. The whole geometric assertion remains **not-certified** internally. Corrected Riesz orientation is used; the later false printed cross-pole equations are not promoted.

### Scoped triangle-phase results and a wording issue

CDI2772–2783 remains **open-to-map as a whole**. [TrianglePhase.lean](../Concise/TrianglePhase.lean) supplies thirteen fully audited components: general non-determination on actual legal compact/ball triangles; the cyclic magnitude identity; completion of the cyclic invariant and determinant by pair data plus an actual phase class modulo 2π; representative invariance and antiunitary reversal; and a counterexample to the stronger every-fixed-fiber reading.

The compact triangle `(1,1,0), (1,-1,0), (1,0,1)` is affine and independent. Its pair packet is `(0,1/4,1/4)`, its cyclic product is zero, and every non-null triangle with that same pair packet has determinant `1/2`. Thus universal fiber variation is false even on legal independent triangles. The distinct-phase witnesses for general non-determination have nonzero cyclic products on both faces. No geometric phase is assigned to zero, and no complete unitary orbit classification is claimed. The weaker general non-determination and invariant-packet reading is supported; the stronger wording is not silently promoted.

## Historical algebraic claim dashboard

The complete original dashboard wording and historical status are retained in the JSON, separately from the current concise status. Its `checked` labels are source reports, not verification performed for this copy.

| IDs | Exact lines in `algebraic/claims.md` | Family still needing correspondence |
| --- | --- | --- |
| UHC.0 | 35 | CH²-native definition/proof guardrail; an interpretation rule, not a mathematical theorem. |
| UHC.1–UHC.7 | 36–42 | Projective strata, pair descent, Gram quadrance, degeneracy, chain incidence and pole spread. |
| UHC.8–UHC.12 | 43–47 | Triple phase, cycle symmetries, Gram expansion and cross-ratio identities. |
| UHC.13–UHC.20 | 48–55 | Null/Heisenberg boundary, contact form, charts/inversion and normalized ball kernel. |
| UHC.21a–UHC.22 | 56–59 | Finite Hermitian quotients, incidence counts and generic source/certificate constructors. The long Stage 3 notes at 67–102 retain their source obligations and adapters. |
| UHC.23–UHC.25 | 60–62 | Field-uniform API, strata routing and projective-unitary covariance. |
| UHC.26–UHC.28 | 63–65 | Triangle/chain calculus, bisectors/CR atlas and analytic/finite polynomial catalogue. Target tags are not substituted for theorem proofs. |
| APP.1–APP.2 | 110–111 | Downstream DRK/FPL normalization/application interpretation; not core geometry premises. |

## FPL analytic claims outside theorem environments

The second pass records **89 separate source items** in JSON field `unnumbered_assertions`: **69 formula claims, 15 definitions, and 5 interpretations**. Each has a stable `FPL:unnumbered:...` ID, exact TeX, line span, source labels, and explicit or inherited assumptions with their own locators. Every item remains **open-to-map**; the inventory does not supply a Lean proof. The count includes repeated comparison-table assertions, which are marked as repetitions rather than independent evidence.

| Reviewed source range | Recorded families and assumptions that must survive mapping |
| --- | --- |
| 390–566 | Signed chart domains; homogeneous/projective carrier and O(3) identification; regular-chart automorphy; feature convergence and positivity; maximal noncompact positive evaluation domain; compact dimension and Veronese rays; Hilbert-space identification; exact norms, measures and reproduction. Preserve distinct section carriers, inner-product convention, degree bounds and the fixed pairing. |
| 721–785 | Label versus section Hamiltonians; diagonalization; compact multiplicities; noncompact complete eigenbasis, operator spectrum, self-adjoint closure domain and strong continuity. A polynomial eigenvalue identity does not discharge the unbounded-operator claims. |
| 787–821 | Marker radius/pairing, overlap formulas, event values, Taylor expansion and metric-speed identification, under the unit-frame conditions and real 0<r<1. The probability description is separately tagged interpretation. |
| 850–867 | Full-event U(2) covariance, including determinant phase and every source section; reindexing with unchanged coefficients. |
| 869–980 | Normalized-overlap bound, zero-free contrast, Hessian and feature-ray metric, signed Hermitian and explicit real-coordinate tensors, radial/transverse factors, positivity and claimed global geometric meaning. Preserve chart and logarithm domains and the factor-three convention. |
| 982–1031 | Radial-plane operator, spectral multiplicities, metric determinant/volume, Ricci/scalar/holomorphic sectional curvature, section-line metric, and geometric origin of the exact reproducing measures. Preserve the stated Kähler form and curvature normalization. |
| 1033–1076 | Chern coefficients in specified frames, directional slot formula, imaginary difference, curvature, zero-free phase relation, marker connection, and return invariance. Distinguish the section-line connection from the carried tangent-frame determinant phase. |
| 1078–1150 | Repeated comparison table; global section action; exact four-event anchor period versus shorter content periods; equal-radius and equal-distance overlap comparisons. The radial comparison uses theta=d/sqrt(3) and 0<theta<pi/4. |
| 1172–1196 | Origin norm, Euclidean sphere/radial normalization integrals, angular orthogonality, monomial formulas, and extension from finite reproduction by density and bounded evaluation. Compact integral formulas retain k<=3. |

Examples of proof obligations surfaced by this pass are global identification with `H⁰(CP²,O(3))`, the determinant-line identity `det T^(1,0)CP²=O(3)`, the noncompact Hamiltonian’s self-adjoint domain and exact spectrum, the stated geometric measures, and comparison-metric normalization. They are recorded as source claims, even where their prose supplies a derivation or citation. The negative-cubic pole claim must be formulated analytically, not equated with totalized field inversion at zero.

This FPL pass covers the selected analytic ranges only. FPL unnumbered claims outside these ranges remain separate scope work. No completeness count over all mathematical prose is asserted.

## CDI displays and selected prose outside named environments

The full 10,381-line CDI source contains **1,177 display equations**. A balanced environment/offset scan, independently cross-checked by a line-oriented scan, found **202 displays outside definition, theorem, proposition, corollary, lemma and proof environments**. All 202 are recorded exactly once, with exact TeX, line and offset locators, SHA-256 hashes, and explicit or inherited domains. The excluded 975 displays comprise 197 in definitions, 214 in propositions, 54 in theorems, 88 in corollaries and 422 in proofs. Nested `aligned`, `array`, `pmatrix` and `gathered` material belongs to its enclosing display; it is not counted again. This source uses only `\[...\]` displays: no `$$` or separate equation/align/gather/multline display environments were found.

The new **301 CDI records** comprise the 202 displays and **99 selected prose/table records**. Their classifications are **223 repetitions, 54 interpretations, 7 definitions and 17 formula claims**; the display subset contains 183 repetitions, 2 interpretations, 7 definitions and 10 formula claims. Repetition records point to located original statements and retain omitted domains; they do not inherit proof status. The finite-field examples, affine pairing/sign/curvature conventions, introductory comparison table and independent prose claims are explicitly distinguished. Adjacent display-context links preserve mathematical completions of prose surrounding formulas.

All 301 records remain **open-to-map**, with no new Lean correspondence or internal `SolutionMembership.ProofMember` certification claimed. The existing 89 FPL records and all 305 named environment records and statuses were preserved. `unnumbered_inventory_scope` now contains separate `FPL` and `CDI` entries; the prior FPL scope is retained verbatim as a JSON object. Coverage is exhaustive for the stated CDI **display** scope. The 99 prose records are a selected review, not an exhaustive inventory of every inline formula, sentence or independent clause.

Four source issues remain visible in the JSON:

- **Cross-pole slot convention:** the first-slot-linear form at 256–260 and 3845–3866 conflicts with `h(a ⊠ b,x)=ν(a,b,x)` at 4494–4505, because the two sides have opposite complex linearity in `x`. The consistent orientation would be `h(x,p)=ν(a,b,x)`, making the cross-pole conjugate-linear in its inputs. Its mixed Lagrange/exterior pairings and determinant covariance characters would then require conjugation. Affected source spans include 4542–4553, 4569–4623, 4626–4678, 4712–4725, and repetitions at 9181–9197, 9904–9922 and 10326–10329. The self-Gram specialization at 4555–4565 and scalar volume determinant at 4680–4710 survive; the manuscript is unchanged, and the checked correction is recorded separately below.
- **Shell square-root domain:** 1018–1051 defines `ψ` under nonzero diagonal product but identifies `η=|ψ|²`. Opposite-sign real diagonals make `η` negative, so the identity needs the positive physical-chart domain or a revised signed normalization. The omitted restriction is flagged, not silently added to the source claim.
- **Compact distance normalization:** CDI305–309 specifies `cos²(d+) = eta+`, as used by the line-distance proof at4189–4237. The radial geodesic proposition at1280–1312 uses `ds+ = 2 dρ/(1+ρ²)` and `r+ = 2 arctan ρ`; half-angle radius also appears at748–756 and3523–3542. The comparison table at8439–8440 prints `2 arccos sqrt(eta+)`. These differ by a factor of two if the compact radius and pair distance are identified. The source remains unchanged; manuscript-wide metric identification must reconcile these conventions; the local angle-normalized corollary must state its chosen presentation explicitly.

- **Local signed-form normalization:** automorphy/connection at 1510–1525 and 1774–1791 uses `h(s(u),s(v))=εB(u,v)`; the homogeneous carrier at 3845–3873 uses `h(s(u),s(v))=B(u,v)`. Raw determinants, connections and moment formulas require an explicit sign bridge even when normalized ratios cancel the difference.
- **Conclusion volume factor:** 10326–10329 suppresses `c_ν`, which the general volume identity at 4680–4694 retains. Equality without that factor requires the signed-unit volume normalization from 4474–4492.

The cross-pole issue has separate checked correction/refutation evidence in [CrossPole.lean](../Concise/CrossPole.lean): `corrected_riesz_exists_unique` proves the corrected orientation for both signs, and `original_riesz_false` refutes the printed orientation. The corrected mixed and determinant-covariance formulas, including general volume scaling, passed the full concise build and exhaustive declaration/axiom audit. The source checker separately verifies this correction record. These are corrections and refutations, **not proofs of the original false equations**. All affected original source records and their open statuses are preserved.

Other abbreviated displays retain their owning domains, including the projected vector's nonisotropic condition, invertible complementary Schur blocks, the `m≥N` trace-recurrence range, and the nonzero vector requirement for a radical witness. Inventory completeness does not resolve these mathematical obligations.

## Assumptions that must remain visible

1. **Space and normalization definitions.** The signed Hermitian/projective models, kernel degree/weight, affine domains and curvature conventions must be matched before transferring formulas. CDI 185–388 and FPL 178–289, 390–566 are starting locators. Defining a specific model is not proving that every full-datum solution has that model.
2. **Legal domains.** Nonzero homogeneous vectors, nonnull self-pairings, nonzero cross-ratio denominators, invertible Gram blocks and linearly independent frames must remain explicit where used. Null-boundary invariants and compact positive-definite invariants have different domains; do not infer a CP² manifold boundary from a response carrier.
3. **Selection family.** FPL `thm:selection` uses the precise kernel/return family, common positive point measure in its noncomplex branches, and the complex unit-anchor/same-generator trace conditions (178–289). `Geometry.dimension_selection` proves its displayed candidate equivalence, not arbitrary-realization coverage.
4. **Analysis.** Equality on the algebraic section span, completion/unitarity, geometric integration with its specified normalization, global projective topology, and differential curvature are different obligations. Preserve the compact finite cubic carrier and the noncompact analytic carrier instead of identifying them.
5. **Representation and finite-field inputs.** Determinant descent, branching/tensor rules, scalar spectra and finite Hermitian incidence require their own representation/field hypotheses. Historical Stage tags and source-constructor fields are not automatic proofs of these inputs.
6. **Two kinds of certificates.** `Geometry.Certificate` contains proved Lean propositions about the construction. `SolutionMembership.ProofMember` carries an accepted internal arithmetic certificate. `MemberGeometry` identifies their actual events/histories; it does not translate every geometry theorem into the arithmetic checker.

## Next source-completion steps

Complete the remaining FPL return/recursive-realization mappings, including Hilbert extensions and all-power section formulas. Then audit CDI families in dependency order: Hermitian/projective pair algebra; normalization/automorphy and cycles; Gram/projector/Schur/finite spectral algebra; differential/measure geometry; representation theory; finite-field specialization. For each stable ID, record its precise Lean statement, retained hypotheses, supplier and axiom report before changing `open-to-map` to a proved status. Continue the inventory outside the reviewed FPL analytic ranges and complete the remaining CDI prose/inline scope; align the historical UHC stages with the same objects. Resolve the recorded source conventions before mapping their affected formulas. The foundational axiom audit and arithmetic completeness boundary remain separate from this source-coverage obligation.

Verification update: 33 CDI assertions and the FPL nonsingularity and
full four-family selection assertions have complete checked correspondences,
giving 35 proved named assertions. This includes the local signed
metric-readout proposition, five contextual exterior-packet propositions and
arbitrary-carrier exterior/polar corollary. Projector descent, pair modulus as
projector trace and arbitrary nonempty closed-cycle trace now also have complete
correspondences, with nonnull domains and reversed operator order explicit.
The triangle-phase row retains
thirteen scoped components and its universal-fiber wording issue.
`scripts/check_source_ledger.py` passed on all 695 exact source records, full CDI
display coverage, and current report/source hashes and compiled locators for
all 35 whole mappings, 136 component records and the separate cross-pole,
Hamiltonian scalar and ordinary-log domain-clarification records. Whole-geometric internal certification remains open;
finite factor, incidence, projection, compatible-expression and power-plan
claims are certified separately.

CDI3264–3290 now has a complete checked commutator/spread correspondence: the
intrinsic squared-commutator trace, signed spread, compact specialization and
interior-ball noncompact specialization. Arbitrary finite-dimensional Hermitian
carriers retain both nonnull diagonal guards; the literal signed matrix bridge
is checked separately. Whole internal certification of this assertion remains
open.

CDI3410–3423 now has a complete checked three-clause covariance correspondence.
The projector and centered projector transform by conjugation; the real moment
pairing transforms by inverse conjugation. The construction descends to actual
projective rays, is independent of representatives and scalar lifts, and has
signed-matrix and admitted-event applications. Nonnull guards and the arbitrary finite-dimensional
Hermitian carrier are retained. Whole internal certification and the separate
Hamiltonian proposition remain open.

`AffineStabilizerMoment` maps the complete two-clause affine stabilizer moment
readout at CDI3462–3481: the actual block-operator moment ratio and its central
radial specialization. It uses the first-linear frame pairing, actual L2 norm,
projective moment/trace and explicit nonnull guards; physical-chart guards are
derived where needed. The local signed-form convention is reconciled with the
later homogeneous form. This adds one whole source correspondence and two
components, without assuming the Hamiltonian identity. Internal certification
of the whole assertion and elimination of scalar/module foundations remain open.

`HamiltonianNormalization` is included in the full audit. It proves the
signed-normalization scalar correction and refutes only the printed
missing-sign equality at CDI3403–3405 using a legal noncompact normalized lift.
The whole Hamiltonian proposition remains open with no promoted components.
This is recorded as separate corrected evidence, not transferred to the
original assertion's proof status.

`RadialMoment` maps the complete three-clause radial moment corollary at
CDI3510–3529. The actual central projective moment is expressed using the
Euclidean feature radius, the doubled compact angular distance and the actual
noncompact distance. Constructed isometric radial curves establish the sine
and hyperbolic-sine readouts, with the exact open-ball domain and zero included.
The doubled compact scale is explicit; it is not silently identified with the
undoubled local-distance convention. The earlier radial/log-kernel assertions
are now supplied by `RadialLogReadouts` below. Independent Riemannian
tensor/path-length comparison, the Hamiltonian identity and whole-geometric
internal certification remain open. Evidence for the moment statement is in
`verification/integration-radial-moment.json`.

`RadialLogReadouts` proves the complete radial contrast pair (CDI1255–1268)
and radial geodesic readouts (CDI1280–1299) from the actual cubic/inverse-cubic
kernel and its positive diagonal square-root normalization. The two signed
contrast formulas and two logarithmic radius formulas are counted as four
components; the existing rho-coordinate identities and actual isometric radial
curves supply supporting evidence. Compact affine points and the exact
noncompact open ball include the origin; nonzero radial overlap is proved.
The compact radial distance is explicitly doubled relative to CDI300–310.
These two whole assertions have no whole-formula internal certificate.

The whole all-pairs assertion CDI1220–1233 remains open. `KernelModulus` now
proves both non-log formulas on the full physical domains, including compact
zero overlap. `LogarithmDomain` proves the exact ordinary-log domain, and the
logarithmic equality is proved with that guard, automatic on the noncompact
Ball. This is a separate domain clarification; totalized `Real.log 0` is not
used to refute or silently discharge the source wording. The
independently printed Riemannian tensor/path-length identification, whole
Hamiltonian identity, scalar/module foundations and internal geometric
certification remain separate. See
`verification/integration-radial-log-readouts.json` and
`verification/integration-radial-log-source-scope.md`.

`KernelModulus.source_modulus_pair` supplies exactly the two non-logarithmic
formulas in CDI 1223 and 1225. `LogarithmDomain` and the guarded logarithmic theorem
provide separate domain-clarification evidence for CDI1229–1231: on physical
faces both log arguments are positive exactly when the off-diagonal signed
pairing is nonzero; the noncompact Ball supplies that condition automatically.
The physical compact pair `(1,0),(-1,0)` has zero overlap. This is not a refutation
of an equality using totalized `Real.log 0`, and no unstated extended-real
logarithm convention is supplied. The whole assertion remains open with two
proved components and no internal certificate. Current source totals are
35 whole assertions, 136 component records and three separately checked
correction records. Evidence is preserved in
`verification/integration-kernel-modulus.json` and
`verification/integration-kernel-modulus-source-scope.md`.

`BisectorDescent.projective_descent` proves the complete signed bisector descent
assertion CDI3995–3998, with one source-clause component. The literal signed
Hermitian polynomial acquires the proved positive common factor under three
independent nonzero representative scales. Its zero locus is an actual set of
projective rays depending only on both focus rays and the test ray. The original
nonnull focus domain is retained; test points need only be nonzero, so isotropic
test rays and zero off-diagonal pairings remain allowed. Equal-pair-modulus
characterization and unitary covariance are proved separately below; metric
interpretation remains a separate assertion. Whole internal `ProofMember` certification remains not-certified.
Evidence and exact scope are in `verification/integration-bisector-descent.json`
and `verification/integration-bisector-descent-source-scope.md`.

The current source checker validates 35 whole named assertions, 136 component
records and three separately checked corrections. The unqualified all-pairs
ordinary-log assertion remains open with its two non-log components; its domain
clarification is not a refutation of totalized `Real.log`. All 116 historical
staging records have integrated successors; their raw bytes remain preserved.

`BisectorReadouts.polynomial_zero_iff_pairEta` proves the complete equal-pair-
modulus assertion CDI3966–3975, retaining nonnull foci and exactly the stated
nonnull test self-pairing. Equal quadrance and equal point-line spread follow
from the already constructed projection readouts, with actual projective
membership as a further consequence. They are derived quantities, with no new
primitive quadrance or spread law.

`BisectorReadouts.bisector_pairing_preserving_image`, in
`PairingPreservingMaps`, proves the complete covariance assertion CDI4023–4030.
Its input is an arbitrary carrier function preserving all signed Hermitian
pairings. A constructed linear recovery map and finite-dimensional algebra
derive linearity and bijectivity; the induced actual projective map then carries
the bisector set onto the bisector of the image foci. Both inclusions are proved,
and isotropic test rays remain allowed. Neither complete assertion has an
internally accepted geometric `ProofMember` certificate. Complex field/module,
finite-dimensional and projective-quotient foundations remain.

The current source ledger records 35 complete named assertions
(33 CDI and 2 FPL), 136 proved clause components and three
separately checked source corrections. Of the 194 CDI asserted environments,
161 remain open; two of the four FPL asserted environments remain open. All
116 historical drafts have audited integrated successors. Earlier proof artifacts
and source claims remain preserved, with the completeness proof replacement
recorded explicitly in the current audit links. The broader foundational goal
remains active.

## Historical 112-source incidence-validity checkpoint

At the preserved 112-source checkpoint, the checked development contained 112 Lean sources,
2,862 public theorem reports and 4,270
module-owned declarations (3,069 theorems). All 95
historical drafts have audited integrated successors; 40 integration manifests
link to the same fresh audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.

For the exact typed join/meet syntax, a nonzero final cross-product result
implies nonzero inputs recursively, including all atom leaves. The existing
checked output-coefficient formulas therefore prove full recursive construction
validity. The actual addition, negation, subtraction, multiplication, reciprocal,
division and finite-power consumer/member/history proofs use this bridge. Five
proof bodies in four existing modules changed; all 253 surviving declarations
in the eight affected modules retain their exact types, universes, kinds and
axiom sets, and the other 248 normalized bodies are preserved. One unused
generated proof helper was retired after checking that it had no incoming
compiled references.

Reciprocal remains projectively valid at zero. Raw projective division is valid
exactly when its two inputs are not simultaneously zero; the existing finite
division consumer still requires a nonzero denominator. No statement, packet
formula, certificate code or scalar domain was weakened. The per-node certificate
prototype remains separately preserved and is not imported.

At that checkpoint, the two power-data interfaces `checked_pointPower` and `power_member_data`
still reached the four older arithmetic-validity theorems through their type and
Number machinery. Their exact dependency paths remain recorded. Removing those
paths requires a lower-layer validity import split and replacement of the
underlying arithmetic suppliers; global removal is not claimed here.

Coefficient-formula solution membership supplies these geometric conclusions
through the existing complex interpretation. Geometric `Valid` is not itself
claimed as a newly encoded internal solution member. Scalar/module foundations,
Nat recursion, Mathlib and the measured standard three Lean axioms remain. The
original 1,830-file snapshot is still reported literally, with metadata drift
separated from strict verification of all 1,823 nonmetadata originals and all
461 copied Drk files. This work did not edit the original development or any
expected snapshot hash.

## Historical 119-source kernel-pairing checkpoint

At the preserved 119-source checkpoint, the checked development contained 119 Lean sources,
2,925 public theorem reports and 4,339
module-owned declarations (3,132 theorems). All 105
historical drafts have audited integrated successors; 41 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections;
all 695 source-record statuses are preserved.

The incidence-validity bridge now has an eleven-declaration lower base and a
five-declaration reciprocal/division facade. Ten public names retain their
statements while changing module ownership. One private helper is renamed and
re-elaborated; its proof body is explicitly not claimed to be identical. Its
generic caller changes the helper reference. Six public arithmetic/carried
proof bodies now use the existing checked coefficient certificates. Compiled
preservation covers 2,367 declarations in the 58 affected module names, with
these stated exceptions. The two preserved power-data interfaces
`checked_pointPower` and `power_member_data` now avoid the six old recipe-validity
suppliers in their complete type/body dependency paths. Fixed coefficient
certificates and the existing scalar and Number foundations remain.

For either face, an arbitrary complex sesquilinear form compatible with the
cubic kernel on the physical ball is exactly `c • signedForm`, where `c^3 = 1`.
Hermitian symmetry is derived for the anchor-normalized representative, which
is uniquely the signed form. Raw pairings retain the scalar phase ambiguity.
The proof uses the nonzero local cubic branch near the anchor and opposite
small affine scales; it does not assume Hermitian symmetry of the raw form or
use projector, quadrance or spread formulas to recover that form.

Actual projectors and retained/discarded norm ratios are independent of this
phase, giving the existing quadrance and spread readouts. Projection uniqueness
keeps the nonnull-pole premise. Totalized ratio equalities do not remove the
nonnull domains needed for geometric normalization. The noncompact kernel
premise is restricted to the actual physical ball; the same ball subset is
sufficient on the compact face.

Accepted cubic coefficient proofs and bare solution members supply these
external geometric consequences through the existing interpretation. This is
not a new internal encoding or solution-membership proof of every geometric
proposition, nor a proof of unrestricted completeness or primitive fixed-point
uniqueness. The compact arbitrary-history bridge has its separately reported
inherited kernel-section supplier; it is not included in the core supplier-absence
claim. Complex scalars, modules, sesquilinearity, chart/ball/kernel semantics,
exponentiation, real topology, Mathlib and the measured Lean axioms remain.

Original proof packages and the sixteen-owner predecessor remain frozen
historical evidence. The original 1,830-file snapshot is reported literally,
including metadata drift, with all 1,823 nonmetadata originals and all 461
copied Drk files independently rechecked. This work did not edit the original
development or any expected snapshot hash.

## Historical 130-source native-geometry checkpoint

At the preserved 130-source checkpoint, the checked development contained 130 Lean sources,
3,335 public theorem reports and 5,192
module-owned declarations (3,629 theorems). All 116
historical drafts have audited integrated successors; 42 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged; this integration adds no
newly mapped whole manuscript assertion.

One full geometric formula is now internally encoded, checked, stored and
proved to reproduce: quadrance plus point-line spread equals one, with both
nonnull self-pairing guards and all six complex coordinate quantifiers. The
same formula schema covers both compact and noncompact signs. It contains
the actual signed pairing, conjugation, inverse, retained projection and
discarded vector expressions. The checker recomputes their guarded algebra;
its input contains complete syntax rather than a geometric theorem name or
an arithmetic sentence asserting checker acceptance.

Term, formula and proof numeral encodings have unconditional decode/encode
roundtrips and injectivity. Raw checking decodes both exact inputs before
checking the formula. The three Init-based core/codec modules have empty
builtin and independently memoized axiom sets, including their generated
declarations. The fresh isolated foundation audit now covers
14 modules and 1,041
declarations (387 theorems), all with empty axiom
sets. This is a dependency result inside the trusted Lean kernel.

The existing execution datum carries the actual formula and proof numeral
sections together with every original source section and every arbitrary
complex valuation register. Native quantifiers range over all actual scalar
sections, and equality compares the interpreted sections. On arbitrary states,
variable interpretation uses their scalar part; the prepared packet registers
and bound values are actual scalar sections. This does not identify arbitrary
non-scalar sections merely from their origin values. Acceptance supplies truth
through a uniform semantics proof; truth is not inserted as a packet data field.
The same admission, successor, events and four-return history retain the whole
packet. The corresponding geometric statement and carried comparison retain
the original nonnull domains. The separately reported carried packet output
and history routes retain the original kernel-section synthesis supplier as
part of their inherited state context. These diagnostics enforce its exact
presence and do not describe those context paths as supplier-free.

The inherited numeral language and earlier coefficient-certificate interfaces
remain intact. Full internal membership of other geometric claims, including
the complete kernel pairing classification, remains open. Complex scalars,
field/star/module structure, chart and kernel semantics, Mathlib and the
measured foundations of the interpretation remain. This checkpoint does not
prove unrestricted completeness, eliminate the scalar substrate, or prove
primitive fixed-point uniqueness. The finite-sample phase successor and
nondegeneracy experiments are not integrated here.

All 4,339 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; no prior mathematical module source is
changed. Historical proof packages, stages and claims remain preserved. The
original 1,830-file snapshot is reported literally, including metadata drift;
all 1,823 nonmetadata originals and all 461 copied Drk files are independently
rechecked. This work did not edit the original development or any expected
snapshot hash.

## Historical 140-source defining-companion checkpoint

At the preserved 140-source checkpoint, the checked development contained 140 Lean sources,
3,480 public theorem reports and 5,519
module-owned declarations (3,790 theorems). All 126
historical drafts have audited integrated successors; 43 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged; this integration adds no
newly mapped whole manuscript assertion.

The complete defining companion proposition is now an encoded generic
unique-pair problem. For every complex determinant value and every unit vector
in complex dimension two, there exists exactly one orthogonal companion with
that determinant. The problem contains the universal parameters, unit premise,
existential pair, both output equations and uniqueness. No nonzero coordinate
or determinant restriction has been added; a zero determinant is allowed.
This is companion uniqueness for each parameter choice, not uniqueness of the
primitive realization, initial state or mathematical universe.

The executable rule checks explicit polynomial linear combinations of equality
premises with exact coefficient-list lengths. A uniform soundness proof derives
existence from the supplied witnesses and uniqueness from the supplied ideal
identities. Problem and certificate numeral encodings have unconditional exact
decode/encode laws and injectivity for arbitrary indices and lists. Raw checking
decodes both complete objects before running the generic checker; malformed or
extra payloads are rejected. No theorem-name opcode or assumed target truth is
used. The four new core/codec modules have empty builtin and independently
memoized axiom sets, including generated declarations. The fresh isolated
foundation audit now covers 18 modules and
1,215 declarations (430
theorems), all with empty axiom sets inside the trusted Lean kernel.

The existing execution datum carries the actual problem and certificate
numeral sections, every original source section and all arbitrary complex
valuation registers. Native universal and unique-existence quantifiers range
over actual scalar sections, with exact assignment and section equality.
Acceptance supplies truth through generic semantics. The same admission,
successor and events preserve the packet through its complete history and
four-return cycle. Arbitrary accepted-code soundness does not call the fixed
companion certificate; the dedicated existence endpoint does supply that
certificate. Inherited state-context dependency paths remain explicitly
reported, rather than being claimed absent from the scalar substrate.

The earlier native quadrance/spread schema remains intact. This new complete
companion clause is progress toward the full reproductive Specification; its
kernel, phase, direction and arbitrary section-expansion clauses remain
separate work. Primitive realization coverage and the intended larger
uniqueness theorem also remain open. Complex scalars, field/star/module laws,
section semantics, Mathlib and the measured logical foundations of the
interpretation remain. This does not establish an axiom-free foundation for
all mathematics or derive Lean's checking rules from the datum.

All 5,192 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; no old mathematical module source is changed.
Historical proof packages, stages and claims remain preserved. The original
1,830-file snapshot is reported literally, including metadata drift; all 1,823
nonmetadata originals and all 461 copied Drk files are independently rechecked.
This work did not edit the original development or any expected snapshot hash.

## Historical 155-source whole-kernel return checkpoint

At the preserved 155-source checkpoint, the checked development contained 155 Lean sources,
3,673 public theorem reports and 5,926
module-owned declarations (4,014 theorems). All 141
historical drafts have audited integrated successors; 44 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged. These native problem schemas
add no newly mapped whole manuscript assertion. The audit contains
1,032 selected route records: the
67
distinct new selected roots comprise 35
ordinary routes and 32 context diagnostics;
the ordinary routes also appear in the construction audit. The
409 per-declaration policy gates,
including 2 shared old equations,
are accounted for separately rather than counted as additional selected roots.

Two complete conditional kernel-return problems now have encoded generic
proofs, exact scalar and native-section meanings, and reproductive membership.
The first states equality of the entire signed two-point degree-three kernel
under an arbitrary unitary two-by-two matrix. The second states the same whole
kernel return for the actual carried tangent generator, including its trace
term, from unit-direction and unit-phase premises. Both compact and noncompact
faces are covered. The inverse is the existing total complex inverse, including
its value at zero; this does not assert analytic continuation through poles.

The generic equality calculus checks explicit premise lookup, guarded ideal
consequences, reflexivity, symmetry, transitivity and operation congruence.
Its problem syntax records parameters, guards, all equality premises and the
conclusion. Complete problem/proof numeral decoders reject malformed or trailing
payloads, with unconditional exact encode/decode and injectivity laws. No
acceptance proxy, theorem-name opcode or assumed target-truth field is used.
The six new core/codec modules have empty builtin and independently memoized
axiom sets. The fresh isolated foundation audit now covers
24 modules and 1,407
declarations (471 theorems), all with empty axiom
sets inside the trusted Lean kernel.

The existing execution datum carries both numeral sections, every original
source section and arbitrary complex valuation registers. Native quantifiers
range over actual scalar sections. Generic accepted-code soundness derives the
encoded proposition without a fixed target certificate. Dedicated construction
endpoints supply the explicit certificates. The source-frame endpoint extracts
kernel carriage and both unit conditions directly from the actual reproduction
witness before applying arbitrary-code soundness. Exact events, whole history
and the four-return cycle preserve the same packet.

Inherited scalar/basis support and source admission/history dependencies remain
explicit context diagnostics with exact TYPE/BODY paths. They are not claimed
absent from the carrier foundation. Arbitrary-code entailments exclude fixed
certificates and the old substantive frame, unitarity and kernel-return laws.
The earlier quadrance/spread and unique-companion members remain intact.

The implemented reproductive Specification already has an external definition
and external existence/unique-output proofs. Its remaining internalization
includes the clause for every indexed section and every finite expansion,
followed by one native Specification sharing the same companion and output
across all clauses. Input kernel, unit-phase and unit-direction foundations,
primitive-realization coverage/selection/uniqueness, and scalar/logical/section
foundations remain open. This does not derive all mathematics or Lean's own
checking rules from the datum.

All 5,519 previously owned declarations retain their compiled statements,
bodies, ownership and axiom sets; only the umbrella import list changes among
old sources. Historical proof packages and claims remain preserved. Unchanged prefix rules
add exactly two newly visible generated equations to 257 old exclusion fields;
all prior exclusions, required suppliers and dependency counts are preserved.
The exact 930 previous route records remain frozen as historical evidence. The raw
1,830-file original snapshot remains reported literally, including metadata
drift; all 1,823 nonmetadata originals and all 461 copied Drk files are rechecked.
This work did not edit the original development or any expected snapshot hash.

## Native finite expansions and external Specification assembly

The current checked development contains 166 Lean sources,
3,772 public theorem reports and 6,119
module-owned declarations (4,121 theorems). All 152
historical drafts have audited integrated successors; 45 integration manifests
link to the fresh main audit. Source coverage remains 35 complete named
assertions, 136 proved components and three separately checked corrections.
All 695 source-record statuses remain unchanged. This integration adds no newly
mapped whole manuscript assertion.

The complete finite-expansion clause now has generic checked proofs, exact
scalar and native-section meanings, and reproductive membership. Its meaning
quantifies every indexed source section and every finite presentation of that
section. The finite list may have arbitrary length and arbitrary complex rows,
including the empty list. The theorem relates the whole transported section
sum to the pullback section, rather than selecting a particular presentation
or reading only one point. A singleton expansion recovers the underlying
kernel identity; the converse holds for every finite presentation.

The generic finite-sum checker applies checked equality proofs row by row.
Its scope check keeps bound variables out of ambient parameters, guards and
premises. Complete problem/proof numeral decoders retain all six problem
fields and the finite binders, reject malformed or trailing payloads, and have
unconditional roundtrip and injectivity proofs. Native rows consist of actual
scalar sections; the interpreted conclusion equates entire section sums.
Both code sections, every original source section and all valuation registers
persist through the same execution datum and exact history.

A separately labelled external assembly now derives a unique full reproductive
Specification output from arbitrary accepted companion and expansion proofs
for an admitted source. It uses one companion, one matrix and one output across
all clauses. Its uniqueness proof uses the checked companion statement. This
is an external Lean assembly of accepted clauses; the whole Specification is
not yet a single numerically encoded, checked and reproductive proposition.
The separate typed joint-sentence experiments are not integrated here.

The audit has 1,119 selected report locations.
The 60
distinct new roots comprise 27 ordinary
routes and 33 context diagnostics;
the ordinary routes are also checked in the construction audit. The
193 new per-declaration policy
gates are counted separately. The external assembly's eight declarations and
seven selected routes are labelled explicitly. Exact inherited scalar,
section-definition, finite-presentation existence and admission/history support
remain recorded. Pure generic acceptance and semantic soundness routes exclude
fixed target certificates and old substantive transport or Specification
conclusions. Actual member/source wrappers retain their exact inherited datum
basis paths, including pullback_section; no blanket independence is claimed
for those wrappers. Nine inherited admission/history endpoints retain exactly
their predecessor support sets.

The four new core/codec modules have empty builtin and independently memoized
axiom sets. The fresh isolated foundation audit covers
28 modules and 1,470
declarations (490 theorems), all with empty axiom
sets inside the trusted Lean kernel. The full geometry still retains its
measured scalar, section, logical and library dependencies.

All 5,926 previously owned declarations retain their raw compiled statements,
bodies, ownership and axiom sets. All 1,032 previous selected route records,
327 defining-clause owner gates and 409 kernel-return owner gates, including
the two shared old equations, remain exact. Only the umbrella import list
changes among old sources. Historical proof packages and claims are preserved.
The raw 1,830-file original snapshot is reported literally, including metadata
drift; all 1,823 nonmetadata originals and all 461 copied Drk files are rechecked.
This work did not edit the original development or any expected snapshot hash.

The remaining internalization target is one checked native Specification with
shared companion/output and all clauses. Input kernel, unit-phase and
unit-direction admission foundations, primitive-realization coverage,
selection and uniqueness, and scalar/logical/section foundations remain open.
The present results do not derive all mathematics or Lean's checking rules
from the datum.
