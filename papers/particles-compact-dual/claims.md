# Claim Table: Particles as Compact Dual Modes

Source TeX: `tex/main.tex`
Source PDF: `pdf/main.pdf`

## Role

Fresh paper (supersedes phase-locked-null-sector, which is preserved + checkpointed). Derives the
Standard Model content from the COMPACT DUAL OBJECT directly, not from the response jet. The jet is
recognized as a HIGHER-STATE REPRESENTATION that carries the modes, not their fundamental geometry.

Naming: the fundamental object = "the compact dual object" (noncompact CH2 presentation, compact CP2
presentation, shared stabilizer U(2),
isometry SU(3)). A particle = "a compact dual mode": (SU(3) rep = color) x (U(2) rep = spin/charge) x
(CH2 depth = mass). Clean break: NO 'closure-response mode' language; jet only as the higher rep.

Discipline (Karl): the jet was MISUSED -- correct but a higher rep, forcing piece-by-piece isolation.
Derive from the fundamental compact dual object directly. CH2 presentation = depth/mass; CP2
presentation = group/multiplet/spin.

## Formal Claims

| ID | Claim | Status |
| --- | --- | --- |
| PCD.1 | Compact dual object: Cartan su(2,1)=k+p, k=u(2) compact (SHARED), p noncompact; p->ip gives su(3), same k. The object has noncompact presentation CH2=SU(2,1)/U(2) and compact presentation CP2=SU(3)/U(2). Both presentations are rank-1, 4-real-dim. The shared U(2) is FORCED. | definition (dual) |
| PCD.2 | The compact dual object = noncompact CH2 presentation + compact CP2 presentation + shared stabilizer U(2) + isometry SU(3) + tangent frame E_x=L_x^perp + radial depth Theta. A compact dual mode = (R_SU(3), R_U(2), r). | definition |
| PCD.3 | **Gauge group = isometry x stabilizer = SU(3) x U(2) = SU(3)_c x SU(2)_L x U(1)_Y.** Color = isometry of CP2 (ambient); weak x hyper = stabilizer (local). Forced by the coset, derives the gauge group + explains why color is ambient/weak is local. | theorem (gauge) |
| PCD.4 | **Matter multiplets = branching 3=2+1 under SU(2)xU(1):** (3,2),(3,1),(1,2),(1,1) = Q_L,u_R,d_R,L_L,e_R[,nu_R] = 15 Weyl (16 with nu_R). | theorem (multiplets) |
| PCD.5 | **Spin = SU(2) of the TANGENT frame E_x (T_x CH2=Hom(L_x,E_x)), DISTINCT from weak SU(2) (internal coset stabilizer).** Two different C^2. Framework FORCES the spin/weak separation the SM postulates. Matter = tangent fundamental -> j=1/2. | theorem (spin) |
| PCD.6 | Charge = Z_6 stabilizer lattice Q=(-2t+3w+3k)/6 in {0,-1,2/3,-1/3}. carrier singlet -> 0,-1; carrier fundamental -> 2/3 (k=+1), -1/3 (k=-1). | theorem (charge) |
| PCD.7 | **sin^2theta = Tr(T3^2)/Tr(Q^2) = (1/2)/(8/3) = 3/16 = 0.1875.** photon = neutral combo decoupled from depth Theta. tree value; measured ~0.23 needs running. | theorem (weinberg) |
| PCD.8 | **Mass = noncompact depth: m ~ e^Theta = cosh^3(r/2), Theta=3log cosh(r/2).** cube = kernel power 3 = dim_C V=3. core well Theta~(3/8)r^2, Hessian 3/4. | theorem (masslaw) |
| PCD.9 | Charged-lepton depth tower (1,6,15)=n(2n-1); cube-roots of measured masses (1,5.91,15.15) at 1-2%. mass-level 216 vs 206.8, 15.6 vs 16.8. | proposition (leptons) |
| PCD.10 | **3 generations = 3 radial depth-copies = 3 roots of the lock cubic N(kappa).** CP2 fixes WHAT (the multiplet), CH2 cubic fixes HOW MANY (3). NOT triality (a generation spans triality classes). | theorem (generations) |
| PCD.11 | **Masslessness = closure-duality: rho->i rho flips depth(Theta); Theta=0 modes are invariant (closure-dual fixed locus) = massless.** photon = depth-decoupled = closure-dual locus. W,Z eat depth -> massive. Geometric origin of masslessness; particle analog of RH critical line. | theorem (massless) |
| PCD.12 | spin-statistics: exchange sign = frame determinant character (-1)^{2j}; rank-2 tangent frame -> fermions. baryon: carrier rank-3, (-1)^3 = matter/antimatter asymmetry. | theorem (statistics) |
| PCD.13 | **The response jet is a HIGHER-STATE REPRESENTATION, not fundamental.** Jet H_ab on {q,u,A,Theta}: A/frame block = compact k=u(2) (gauge/multiplet/spin/charge); Theta block = noncompact p (mass); A-Theta cross = interface (mixing). Carries both isometries; correct but over-built. NEW DIVISION: kinematics from geometry alone (no jet), DYNAMICS from the jet (legit, not forbidden -- it's the proper higher-rep tool for the response spectrum). | proposition (jet) |

## Ported from old paper (phase-locked-null-sector), recast in compact dual framing (2026-06-14)

The old paper (2802 lines, ~50 results) had vastly more than the fresh draft kept. Karl: "I think you
are missing quite a bit." Ported EVERYTHING; reconciled jet tension by deriving kinematics from
compact dual geometry where possible, jet only for dynamics.

| ID | Claim | Status |
| --- | --- | --- |
| PCD.Z6a | **Z6 DERIVED in-paper (was a one-line cite):** compact forms U(3),U(2); shared normalization (det U det V=1) forces S(U(3)xU(2)); explicit Phi(A,B,zeta)=(zeta^2 A, zeta^-3 B) iso S(U(3)xU(2))=(SU(3)xSU(2)xU(1))/Z6, kernel = 6th roots. Charge coord Q=(-2t+3w+3k)/6 from the (2,-3) grading. | prop+2 thm (cptforms, su3u2, z6) |
| PCD.C1 | **Confinement = PURE GEOMETRY (no jet):** boundary-source test (B1 no radial contrast, B2 boundary persistence, B3 scalar descent). Charge scalar Q passes (QED/photon). Nontrivial SU(3) has NO scalar image (Schur / tracelessness) -> no massless colored source -> color confined to interior/colorless composites. | def+thm+lem+thm (boundarysource, qboundary, colornoscalar, colornosource) |
| PCD.C2 | **Color mass gap closed by compact dual stiffness:** the superseded coercivity target `kappa_C>0` is replaced by the compact dual carrier Hessian theorem `H_CC^cd=(3/4)C2`, proved in `../yang-mills-mass-gap/`. Hence `Delta_C >= (3/4) min C2(rho)>0` on non-singlet carrier rows; C2(3)=4/3 and C2(8)=3 give thresholds 1 and 9/4. Confinement remains geometric; the quantitative gap no longer depends on the response jet. | theorem (closed in yang-mills-mass-gap) |
| PCD.D1 | **Dynamical spectrum from the jet.** Two signs: H_AA=-omega^2<0 (JK^2=-1), H_TT=+mu^2>0 (convex potential). Single-locus: A->massless spin-1 charged (winding n_A), Theta->massive neutral spin-0 = dark load, u->no standalone (must weld), q->defects/zero modes. | lemma+theorem (twosigns, single) |
| PCD.D2 | **Charge always adds mass:** u-A Schur owner H_(u|A)=H_uu+|H_uA|^2/(omega^2+lambda)>H_uu (positive EM self-energy from negative phase sign). No massless charged matter. CORRECTED (Karl: "spin 1/2 originates from the C2 doublet, attributable to geometry not the jet"): spin-1/2 is NOT a conclusion of this dynamical theorem -- it is the C^2 tangent-frame doublet fixed geometrically in thm:spin (PCD.5), independent of the Schur owner. The dynamics adds ONLY that the spin-1/2 frame vector, once charged, is massive. Removed 'spin one-half' from the theorem STATEMENT; proof now cites thm:spin as pure geometry. SM table row split: "charge always adds mass" = jet(dynamics); spin row stays "compact (tangent)" geometry. prop:jet tightened: jet CARRIES spin (faithful higher rep) but does NOT supply it. | theorem (chargemass) |
| PCD.D3 | **W/Z/gamma split (dynamical):** A-Theta 2x2, eigenvalues lambda_+>0 massive, lambda_-<0 oscillatory always; mixing tan2theta=-2|H_AT|/(omega^2+mu^2). Charged frame gens -> W+-; neutral mix -> gamma (Theta-decoupled, massless) + Z (massive). Photon DERIVED as decoupled dir. Refines kinematic weinberg. | theorem (ew) |
| PCD.D4 | **Forced triple = lock cubic:** N(kappa)=H_Tu+(H_TA+T_TuA)kappa+(1/2)T_TAA kappa^2+(1/4)Q_TAAA kappa^3; saturation->cubic; quadratic discriminant c1^2+2 H_TT H_Tu>0 (convex sign), 3rd root from saturation -> EXACTLY 3 real roots = 3 generations. Phase-index folding gives c2~-(1/2)H_TT. | theorem (triple) |
| PCD.N0 | **NEW PARTICLES ARE GEOMETRIC.** The comparison plane (Theta,A) is LORENTZIAN inside the compact dual object: second-variation form Q=+dTheta^2 - dA^2 (Theta convex +, A phase - via JK^2=-1), signature (1,1). Null cone dTheta=±dA = two null directions n_±. The duality sigma=rho->i rho acts as diag(-1,+1) (flips noncompact Theta, fixes compact A) and SWAPS n_+ <-> n_- while preserving nullity. Neither null dir is closure-dual alone; the PAIR {n_+,n_-} is sigma-invariant = an oscillating stable pair across the two presentations of the compact dual object. Three sigma-types: pure-A FIXED (photon, closure-dual), pure-Theta FLIPPED (massive/dark load), null pair SWAPPED (the new carriers). PURE GEOMETRY, no u, no jet. FD-verified (/tmp). CORRECTS earlier 'jet-only' filing. | theorem (nullgeom) + remark (oscpair) |
| PCD.N1 | **The carriers = transport welded to a geometric null direction.** Lock D_u=kappa JK = transport rotates in (Theta,A) at rate kappa (welded to complex structure JK). H_uu|lock=-kappa^2<0 (negative bare inertia). u-A: kappa^2=|H_uA|^2/(omega^2+lambda) real -> transport rides null dir n_±; distinct from photon iff H_uA!=0; lock-charge = correlation n_A - kappa^-1 w_u crosses K/state boundary -> NO classical projection; nullness=reproduction (survives T_K). u-Theta: 2nd carrier, real for lambda>mu^2. JET SUPPLIES ONLY existence of real kappa (rideability); the null direction it lands on is GEOMETRIC (PCD.N0). Survival table updated: row 1 = 'present in CH2/CP2 geometry? Yes'. | lemma+5 thm (negbare, uAnull, distinct, reproduce, uTnull) |
| PCD.G1 | **Generation cubic = shell-core bifurcation:** f(rho)=3log rho+(3b/2-4)log(1-rho^2); rho_*^2=3/(3b-5); f''=-2(3b-5)^2/(3b-8) degenerates at beta_G=8/3; cubic normal form, 3 real branches. beta_G=depth-zero p=3b/2-4=0. Leptons core (b>bG), quarks shell (2<b<bG). | 2 prop (bifurc, depthzero) |
| PCD.G2 | **Quark center |q|~4.9 FORWARD from mixing:** q+1/q=-2(x^2/y+1); at beta_G depth-zero omega^2=mu^2 -> x=5/4 from sin^2theta=3/16; y=1 -> q+1/q=-41/8 -> |q|=4.92. DERIVED forward, not inverted from masses (back-extract ~4.5). FD-verified. | proposition (qcenter) |
| PCD.B1 | **Baryon asymmetry from carrier character:** closure conjugation C, det_R(C|C^m)=(-1)^m; carrier rank-3 ODD (-1), frame rank-2 EVEN (+1). Baryon odd-residue projection != 0 -> asymmetry; leptons even -> none. Baryon sign (rank-3 carrier) != statistics sign (rank-2 frame); both det characters, different factors. | theorem (baryon) |
| PCD.R1 | **Running: radial depth = RG scale.** Coupling at depth Theta differs from closure-origin by entropy-monotone radial flow (2nd law D_u Theta>0). sin^2theta=3/16 tree -> 0.23 measured by running; lepton tower residuals 1-2%. Quantitative endpoint OPEN (tgt:running). | theorem (running) |
| PCD.SM | **Full SM correspondence table** (2 tables): structural sources + mode-by-mode (gamma/W/Z/gluons/Higgs=Theta/leptons/quarks + gravity=R_Theta/dark matter=H_TT/dark energy=branch tension + new null carriers). | tables |

## Open theorem-targets (honest ledger, restored)

- closed:tgt:kappac -- carrier stiffness target superseded by the compact dual theorem
  `H_CC^cd=(3/4)C2` in `../yang-mills-mass-gap/`; no response-jet proof obligation remains for
  the color mass gap.
- tgt:running -- quantitative flow 3/16 -> 0.23 and lepton residuals.
- tgt:spinstat -- frame ROTATION character (-1)^2j is proved; the EXCHANGE statistics path is open.

## Verified against baseline (regenerate_measurements.py from phase-locked-null-sector)

All numbers match: sin^2theta=3/16; lepton depths (1,5.91,15.15) vs (1,6,15); Tr(Q^2)=8/3; one
generation 15(+1)=16 Weyl; Theta~(3/8)r^2 Hessian 3/4. FD-verified.

## What comes from where

CP2 presentation (compact) = group/multiplet/spin/charge/statistics (discrete); CH2 presentation
(noncompact) = mass/generation count (depth); closure-dual fixed locus = massless. Same presentation
split as periodic table (capacities CP2/ordering CH2) and RH (spectral CP2/arithmetic CH2).

## Upgrades over the old (jet-first) paper

- Gauge group DERIVED as isometry x stabilizer (was: carved from determinant lock).
- Spin/weak DISTINCTION forced (tangent frame vs internal stabilizer) -- SM postulates it.
- masslessness = closure-dual locus (geometric origin).
- No piece-by-piece jet isolation; the jet is relegated to the higher-rep confirmation.

## DISCARDED (numerology, skeptic-killed)

Bare (l+1)^2 band degeneracy = SM content. l=2->9 != 12 gauge bosons; bosonic count != fermionic dof.
Replaced by the BRANCHING (PCD.4), which carries spin+charge and gives 16 legitimately.

## Open / next

- The spin/weak two-frame distinction (PCD.5) deserves a fuller rigorous treatment (tangent E_x
  Lorentz little group vs internal coset stabilizer) -- stated, could be deepened.
- sin^2theta as "charge-depth cross-coupling" (PCD.7): the trace is over the multiplet (compact); the
  'interface to depth' framing is the subtle link, written carefully but could be sharpened.
- Gauge-group two ways CONFIRMED: coset isometryxstabilizer (PCD.3) AND finite S(U(3)xU(2))
  determinant-lock (PCD.Z6a) now BOTH in-paper -> same group.
- The remaining open theorem-targets above (running, spin-statistics exchange) are the honest
  residual gaps; the former `kappa_C` mass-gap target is closed by the compact dual mass-gap paper.
- Paper grew 10pp->17pp restoring confinement, dynamical spectrum, null carriers, real cubic, baryon,
  running, open ledger (Karl: "you are missing quite a bit"). regenerate_measurements.py updated
  (qforward |q|=4.92, Casimir gaps, beta_G depth-zero) -- all FD-verified.
