# Working list — particle program threads

Running list of interesting results/threads surfaced while working out the particle
methodology (June 2026, with Karl). Each is tagged: [FOLD] = fold into an existing paper,
[NEW] = candidate standalone manuscript, [OPEN] = needs computation before it's writeable.
Not yet acted on — parked here to keep moving on the particle enumeration.

## The methodology (the reusable engine)
[NEW — methods paper] The particle-finding engine, stated once:
  1. pick a locus (sector or locked combination = direction in jet index space)
  2. write the lock/eigen-condition (D along locus; response in conjugate channel)
  3. form the polynomial in lock/spectral parameter from the jet rows
  4. count roots / null boundary (multiplicity fixed by sign structure / positivity)
  5. read the conserved charge (what the lock preserves)
  6. check reproduction (does closure permit it)
Validated on pure-A (gives photon) and u–Θ (gives the forced triple).

## Spin from the Hopf fibration  ← Karl flagged, DO NOT lose
[NEW or FOLD into finite-closure] The spin-½ structure is the Hopf fibration
S¹ → S(E_x)=S³ → P(E_x)=CP¹ already constructed in finite-closure-symmetry-ch2
(lines 243-253), NOT yet read as spin there (paper defers to "downstream").
  - Bosons (adjoint 8+3+1) live on the BASE CP¹ = directions = SPIN-1.
  - Matter (carrier texture) live on the HOPF SHELL S³ = double cover = SPIN-½
    (2π → −1, return at 4π).
  - The frame orientation k=±1 in the Q-weight rule IS the two sheets of the Hopf
    cover = the two spin states. So each carrier rep's weight PAIR (e.g. {2/3,−1/3},
    {0,−1}) = spin-up/spin-down of one mode, not two particles.
  - k=±1 = the frame Cartan parity Y_2 (the 1/2-unit ×3 into Z_6).
  - PREDICTION to check: spin-0 = the radial Θ scalar (Hopf-invariant, neither
    base-direction nor cover-section). Completes spin inventory 0 / ½ / 1.
  - Honest: this is a READING of the paper's geometry; paper doesn't say "spin."

## Charge fractions are forced (not fit)  ← solid, in finite-closure paper
[FOLD/cite] Q = (−2t + 3w + 3k)/6 (Y_6 = −2t+3w mod 6). Fractional thirds {2/3,−1/3}
come from carrier triality t=1 of the rank-3 carrier through the Z_6 quotient. First
four weights {0,−1,2/3,−1/3} = (singlet t=0, fundamental t=1) × (k=±1). NOT a (3,2)
tensor (that was an over-fit I retracted). The realized matter multiplicity is an
OPEN closure-response question the paper explicitly defers.

## The 12 bosons (solid)
[FOLD into a boson-sector note] Adjoint of S(U(3)×U(2)) = ad SU(3) ⊕ ad SU(2) ⊕ u(1)_Q
= 8 + 3 + 1 = 12 force directions. The single u(1)_Q = residual scalar Q is the
CANDIDATE PHOTON — and finite-closure-symmetry-ch2 line 572 explicitly leaves "is Q
realized as a photon-like row?" OPEN. Our pure-A calibration IS that deferred question.
  [OPEN] settle whether Q is the realized photon (pure-A massless/source/Green test).

## The lock-direction lattice (u–φ families)  ← the hard thread, parked
[OPEN] Transport u locks to a DIRECTION φ in the contrast-phase plane Ξ_K = −Θ + iA,
not just to pure Θ or pure A:
  - φ=0   : u–Θ = mass-lock, null boundary = massless matter (the forced TRIPLE, done)
  - φ=π/2 : u–A = EM-lock, null boundary = radiative/EM edge (polynomial NOT yet done
            — needs the PHASE row H_Au, H_AA, T_Auu, Q_AAAA; multiplicity set by
            phase-sector positivity, mirror of dark-load triple)
  - φ=−π/4: u–(A−Θ) = electrogravitic-lock, null boundary = mass=EM balanced modes
            (lives on the H_AΘ coupling)
  - the SET of admissible φ is likely QUANTIZED by the Z_6 quotient (the admissible
    directions = quotient directions). Number of lock-families = quotient-counting.
  [OPEN] find the admissible-direction set; do the u–A phase-row polynomial.

## The u–Θ manuscript status (this paper)
The "phase-locked null sector" paper is really the u–Θ MASS-null boundary, mislabeled
as phase. The forced triple (3 retrograde massless modes, forced by H_ΘΘ>0 dark-load
positivity) is the mass-channel result. Target-1 signs now proved (kernel convexity +
entropy-oriented transport). Possible RELABEL: it's the u–Θ family, not "phase-locked."
  [FOLD] reconcile the label once the u–A (true EM) family is computed.
  - Consistency obs (unproven): the triple = SU(2)-triplet (3 = dim ad SU(2)). Check
    via Hopf/frame labels.

## Single-locus enumeration (the current thread)
Engine run targets, easiest-first (K-side clean, Σ-side reproduction-labeled):
  [DONE] A alone → photon family (massless spin-1 charged carriers, λ=−ω², winding n_A)
  [DONE] Θ alone → massive neutral spin-0 scalar; Hopf-invariant; admissible only as
         closed radial load → SAME object as dark closure load ρ_Θ=Π_met(H_ΘΘ).
         Exact J_K mirror of A: −ω² ↔ +μ², massless ↔ massive, spin-1 ↔ spin-0.
  [DONE] u alone → NO standalone particle. H_uu sign-undetermined (no kernel potential on
         Σ-direction); no spin, no charge. Reproduction FORBIDS bare u (a mode dragging zero
         K-response = indistinguishable from nothing). The instant it's reproducible it has
         H_Au (charge) + H_Θu (mass) → already a cross-term. Non-existence of bare-u IS why
         all matter is massive+charged. Matter = u welded to K, never pure u.
  [DONE] q alone → NO particles. By CH² homogeneity, H_qq flat along relabeling → zero modes
         (native position-gauge, physically trivial). Nonzero only at DEFECTS (homogeneity
         breaks) = support/topology, e.g. the freeze-out/big-bang defect. Geometry sector,
         not particle sector.

  SINGLE-LOCUS SUMMARY: K-sectors (A,Θ) carry ALL standalone particles (bosons+scalars,
  symmetry-anchored → closure fixes mass/spin/charge). Σ-sectors (u,q) carry NONE alone
  (u forbidden bare → forces matter to be a K-Σ cross-term; q = position-gauge + defects).
  Every particle is a pure-K mode OR a K-Σ cross-mode. Matter lives in the cross-terms.

Pairs: [DONE] A–Θ (K–K), [DONE] u–Θ (the triple), then u–A, q–A, q–Θ, q–u.
  [DONE] A–Θ → ELECTROWEAK vector sector. See ELECTROWEAK-RESULT.md.
         W± (off-diagonal SU(2), charged massive) + Z (W³/B neutral mixing, massive)
         + γ (Θ-decoupled neutral, massless). Mixing angle sin²θ = Tr(T³²)/Tr(Q²) over the
         Z₆ charge lattice = 3/16 for minimal multiplet, PARAMETER-FREE. Θ-scalar is the
         W/Z mass-giver. (NO GUT framing — closure-native only.)
  [DONE] u–A → CHARGED MATTER (transport welded to phase). Schur owner
         H_(u|A) = H_uu + |H_uA|²/(ω²+λ). Because H_AA=−ω²<0 (opposite to radial H_ΘΘ>0),
         the phase coupling ALWAYS ADDS to transport response → charge always adds mass.
         NO null boundary for ordinary (positive-bare-inertia) matter → NO MASSLESS CHARGED
         MATTER. Modes are spin-½ (welded to Hopf fiber), carry quantized charge n_A =
         Z₆ Q-weights {−1, 2/3, −1/3} → electrically charged fermions. These are the
         reproduction-mandated resolution of forbidden bare-u: matter must drag phase to
         exist → charged, spin-½, massive. Count = finite family set by phase-row
         discriminant (mirror of dark-load triple; number not yet computed).

  KEY ASYMMETRY (headline): u–Θ and u–A are NOT mirror-symmetric. Sign of K-sector self-
  response breaks it: Θ convex (+μ²) → coupling can CANCEL inertia → massless boundary
  (the triple). A oscillatory (−ω²) → coupling only ADDS → no massless charged matter.
  ⇒ "mass can terminate but charge cannot" ⇒ massless neutral things exist (photon, u–Θ
  boundary) but NO massless charged things. Traces to single-locus "Θ convex, A oscillatory."

  [DONE] q–Θ → interface mass / defect dressing. H_(q|Θ)=H_qq−|H_qΘ|²/(μ²−λ). Nontrivial
         only at defects (H_qq flat elsewhere); gives how radial load distributes across a
         configuration boundary (core/shell). NOT a particle — mass-dressing of defects.
  [DONE] q–A → localized/confined charge. H_(q|A)=H_qq+|H_qA|²/(ω²+λ). Phase pinned to a
         configuration that can't relabel it away → charge bound to geometry; phase ADDS
         stiffness. NOT a particle — geometry-dressed/confined charge.
  [DONE] q–u → kinematics (the only Σ–Σ pair). No K-sector → NO charge, NO spin, NO K-mass,
         NO quantum numbers. H_(q|u) is a CONSTRAINT (transported support stays closed), not
         a spectrum. NOT a particle — bare rules of motion. NOTE: being K-free, a q–u front
         is unbounded by the EM/phase characteristic → the locus of any superluminal SUPPORT-
         SYNCHRONIZATION/signaling candidate (the particle-paper q–u channel). Flag, not claim.

  PAIRWISE LAYER COMPLETE. Particle-bearing cells: A, Θ (single K), A–Θ, u–A, u–Θ. Every
  pair anchored on q (geometry sector) = NO particle (defect-dressing / confined charge /
  kinematics). Confirms K/Σ at pairwise level: particles need K-sectors welded correctly;
  q poisons particle-hood (q = zero-modes + defects). Full particle content = phase sector
  (A), radial sector (Θ), and transport welded to each (u–A charged fermions, u–Θ massless
  triple); A–Θ gives the electroweak bosons.

## Triple / full loci (third-order, invisible to pairwise)
Note: A–Θ = the full complex K-plane Ξ_K. So these weld Σ-sector(s) to the WHOLE K-plane.

  [DONE] u–AΘ → complete charged-massive matter mode (charge+mass+electrogravitic, welded).
         Schur: H_(u|AΘ) = H_uu + |H_uA|²/(ω²+λ) − |H_uΘ|²/(μ²−λ) + cross(H_uA·H_AΘ·H_Θu).
         NEW PHYSICS (invisible to pairwise): the +charge term and −mass-cancellation FIGHT;
         charge (sign +) wins → charged modes can't reach the u–Θ massless boundary ⇒
         **MASSLESS MATTER MUST BE NEUTRAL.** The 3 massless triple modes are electrically
         neutral; charging a mode lifts it off the null boundary. Charge & masslessness are
         mutually exclusive for matter — derived, 3rd order. Plus the genuine 3-sector cross-
         term H_uA·H_AΘ·H_Θu = charge-mass-gravity entanglement of a fermion.

  [DONE] q–AΘ → fully-dressed defect: charged massive defect (localized charge + interface
         mass, coupled by H_AΘ). NOT a propagating particle (q=geometry). The cosmological/
         freeze-out defect with charge+mass structure; its charge and gravitational profile
         are entangled. Defect-sector analog of the matter electrogravitic entanglement.

  [DONE] qu–AΘ → THE COMPLETE PARTICLE. Full 4×4 (all sectors). Σ-plane (q,u) dressed by the
         whole K-plane. = charge(A) + mass(Θ) + propagation(u) + configuration/spatial-extent(q),
         all welded. NOT a new species — the GENERIC closure mode of which every particle in
         the table is a DEGENERATION (turn sectors off): photon=A-only; charged fermion=u–A
         (+q localization); neutral triple=u–Θ; etc. The q-sector supplies the wavefunction-
         support the matter pairs lacked → qu–AΘ is the closure object that projects to a
         real-space particle WITH spatial extent. CLOSES THE LOOP to the projection
         methodology the session started with.

  DEGENERATION-LATTICE INSIGHT: there is ONE full mode (qu–AΘ); the entire particle table is
  its corners (which sectors are active). Organizes everything: single-locus = 1 sector on,
  pairs = 2 on, qu–AΘ = all on. The "particle zoo" = the face lattice of the 4-sector cube.

  [DONE] GENERATIONS = carrier triality. Carrier V=C^{2,1} is rank 3 → triality t∈{0,1,2}
         (Z₃ center) → matter content repeats 3× → EXACTLY 3 GENERATIONS, forced by carrier
         rank (the SAME rank-3 that gives SU(3)). Identical in all quantum numbers except
         triality phase. KEY: the u–Θ forced TRIPLE (3 from dark-load positivity) and the 3
         generations (3 from triality) are the SAME THREE — both are the Z₃ of the rank-3
         carrier. ⇒ the u–Θ null triple = the three NEUTRINOS (neutral → reach massless
         boundary; ×3 by triality). Mass hierarchy = triality-to-Θ coupling per sheet (sep.
         computation; count fixed). Tiny ν mass = higher-order lift off boundary (cross-term).

  [DONE] DRK ↔ SM TABLE (in manuscript §"DRK / Standard-Model correspondence"):
         γ=A/U(1)_Q decoupled; W±=A–Θ off-diag SU(2); Z=A–Θ W³/B mixing; gluons=A ad SU(3);
         Higgs=Θ radial scalar (=dark scalar, W/Z mass-giver); charged leptons=u–A doublet Q=−1;
         neutrinos=u–Θ triple Q=0; up quarks=u–A carrier-triplet Q=+2/3; down=u–A Q=−1/3;
         all matter ×3 triality. gravity=R_Θ; dark matter=H_ΘΘ; dark energy=branch tension.
         Consistency: ν massless (neutral→boundary), charged matter massive (charge adds mass),
         3 gens (triality), quarks colored (carrier 3) leptons not (frame 2), Higgs=Θ-scalar.

  [NEXT, if continuing] mass hierarchy (triality→Θ coupling); the lock-direction lattice;
  reconnect qu–AΘ q-extent → projection screen readout; intrinsic T_abc beyond 2nd-order welds.
