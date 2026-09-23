# Claim Table: The Periodic Table as a Compact-Dual Band Transform

Source TeX: `tex/main.tex`
Source PDF: `pdf/main.pdf`

## Role

Applies the compact-dual transform to atomic structure. The shared CH^2/CP^2 invariant supplies shell
CAPACITIES; CH^2 spectral depth supplies the BARE ordering scale; and the occupied response jet supplies
mode-dependent SCREENING that changes the order. The bridge is ell=n+k. The bare specialization
reproduces the Madelung sequence through xenon, including 4s-before-3d. The heavy d/f ordering requires
explicit evaluation of the occupied polarization operator and is not proved by the bare scan.

Discipline (Karl): capacities from CP^2, EVERYTHING ELSE from CH^2. No imports (no Peter-Weyl: the
band tower is derived as standing waves of the dual metric). Derive, don't fit. The combinatorial scan
was used to find WHAT comes from where (not to fit), then the winning terms were derived.

## Formal Claims

| ID | Claim | Status |
| --- | --- | --- |
| PT2.1 | Compact dual is canonical: p->ip sends CH^2=SU(2,1)/U(2) -> CP^2=SU(3)/U(2), curvature -1->+1, signature (2,1)->(3,0). In ball radial coord: rho->i*rho sends Bergman metric -> Fubini-Study metric. Noncompact boundary rho=1 (where measure (1-||z||^2)^-4 diverges) -> smooth point where CP^2 closes. | principle (dual) |
| PT2.2 | Band tower = standing waves of FS metric, quantized by regularity at origin + at the closing point -> integer ell, eigenvalue ell(ell+2), degeneracy (ell+1)^2. NO Peter-Weyl. | theorem (tower) |
| PT2.3 | Degeneracy (ell+1)^2 derived on CH^2: matched holomorphic x antiholomorphic monomials of degree ell in 2 ball coords = (ell+1)x(ell+1). Naive real radial x angular count on CP^2 overcounts (gives 10 at ell=2) by ignoring Kahler locking; holomorphic count respects it. | theorem (tower) |
| PT2.4 | Multiplicity transport lemma: level degeneracy same on CH^2 and CP^2, because p->ip fixes the U(2) stabilizer that does the counting; continuation is a U(2)-equivariant bijection. | lemma (mult) |
| PT2.5 | Shell capacities = 2(ell+1)^2 = 2,8,18,32 (spin doublet x degeneracy). = sum_{k<=ell} 2(2k+1), so band decomposes into angular sub-pieces 2(2k+1) = s,p,d,f = 2,6,10,14. THIS IS CP^2's ONLY job. | corollary (cap) |
| PT2.6 | Ordering bridge: ell = n+k (radial nodes + angular). CH^2 discrete series label s=n+k+1, band eigenvalue Lambda=s(s+2). | bridge |
| PT2.7 | Nucleus charge Z = real-space (CP^2) point source; couples to CH^2 mode via transform of point source = frequency-space Green's function Z/Lambda. The ONE cross-space transform. | construction |
| PT2.8 | **Node coupling (n+1) DERIVED:** Bergman diagonal (1-rho^2)^-3 (exponent -3 = dim V=C^3). Under forced split V=L_x(+)E_x, mode (n,k) in Sym^k(E_x) (x) L_x^n. Fixing angular Sym^k absorbs ONE kernel factor, leaving rank-2 residual radial kernel (1-rho^2)^-2 = sum (n+1) rho^2n. Coefficient (n+1) = node coupling. (Unreduced -3 gives C(n+2,2), double-counts angular into radial; fixing k removes one factor -> linear (n+1).) | theorem (nodecoupling) |
| PT2.9 | **Static screening derived:** G0=Q0 L_c^+ Q0. Occupied A-response vectors r_a=P_A(D_A T_K)_psi_a define R_F and the Green Gram packet M_F=R_F^*G0R_F. The conditional response is G_F^stat=G0-G0 R_F M_F^+ R_F^* G0, with 0<=G_F^stat<=G0. | proposition (staticscreen) |
| PT2.9a | **Candidate screening calculation:** gamma_F,i=<e_i,G_F^stat e_i>=1/Lambda_i-b_F,i^*M_F^+b_F,i. Thus 0<=gamma_F,i<=1/Lambda_i. For one occupied response gamma=(1/Lambda)(1-eta); for two gamma=(1/Lambda) D_abi/(1-eta_ab); generally gamma/(1/Lambda) is the normalized Schur determinant ratio. | equations (gamma, onescreen, twoscreen) |
| PT2.9b | **Dynamic screening:** occupied relaxation gives L_F^eff=H_AA-H_AF H_FF^+ H_FA and Pi_F=L_F^eff-L_c; G_F^dyn=Q0(L_F^eff)^+Q0. Third responses T_Aab generate frequency, temperature, and occupancy variation. | response-jet extension |
| PT2.9c | **Screened filling energy:** E_F,a(n,k)=s-alpha*(beta) Z(n+1)gamma_F,nka. Fill by minimizing E at running Z, then update R_F, M_F, and Pi_F. alpha*(beta)=(3/4)c(beta) remains one common thermodynamic strength; screening is not absorbed into alpha*. | definition (E) |
| PT2.9d | **Bare specialization:** R_F=0 gives E^(0)(n,k)=(n+k+1)-alpha* Z(n+1)/[(n+k+1)(n+k+3)]. This is a benchmark, not the full many-electron law. | corollary (bareE) |
| PT2.10 | **Verified bare range:** R_F=0 reproduces 1s | 2s 2p | 3s 3p | 4s 3d 4p | 5s 4d 5p, including the 4s/3d and 5s/4d inversions, through xenon. Heavy 4f/5d and 5f/6d placement requires the screened response calculation. | theorem (madelung) |
| PT2.11 | **Verified bare closures:** Z=2,10,18,36,54. The capacity theorem permits later closures, but Rn=86 is not established until the screened f-block ordering is evaluated. | theorem (madelung) |
| PT2.12 | **Screened ordering inequalities:** i precedes j iff alpha* Z [w_i gamma_F,i-w_j gamma_F,j] > s_i-s_j. The admissible alpha set is the intersection of these inequalities over every filled datum. The old [0.6,0.8] interval was an unscreened scan and is not the screened many-electron window. | theorem (select) |
| PT2.13 | Z_6 determinant-lock charge Y_6 = -2n+3k is real structure: 4s AND 3d both have Y_6=0 mod 6 (resonant) -> explains their notorious near-degeneracy. But Z_6 is NOT the ordering mechanism (scan ruled it out). | remark |
| PT2.14 | The earlier combinatorial scan used the bare source and therefore cannot rule out screening in the order. Screening changes relative levels whenever b_F,i^*M_F^+b_F,i differs between candidates. | corrected scan interpretation |

## What comes from where (the settled partition)

| Quantity | Space | Role |
| --- | --- | --- |
| capacities 2(ell+1)^2 | CP^2 | shell sizes (ell=n+k) |
| level s=n+k+1, Lambda=s(s+2) | CH^2 | bare depth and angular dependence |
| node coupling (n+1) | CH^2 (carrier line) | from (1-rho^2)^-2 |
| alpha*=(3/4)c(beta) | CH^2 Hessian + thermodynamics | common source strength |
| Z_6 charge -2n+3k | CH^2 (det-lock) | 4s/3d resonance, NOT ordering |
| point source Z/Lambda | CP^2 -> CH^2 | the one cross-space transform |
| occupied map R_F and Gram M_F | compact-dual response | exact static Schur screening |
| relaxation polarization Pi_F | response jet | dynamical screening and occupied relaxation |
| screened resolvent G_F | conditional compact-dual response | source readout for current filled datum |

## Derivation history (errors caught, important)

- CP^2 standing-wave degeneracy: naive count gave 10 at ell=2; FIXED by counting holomorphically on
  CH^2 (Kahler locking) -> (ell+1)^2.
- Ordering node weight: real-space radial integral gave divergent/wrong (n^3); the boundary divergence
  is the tell that it must be done in frequency space. Resolved: (n+1) from the rank-2 residual kernel.
- Recurring error: confusing DIMENSION (=capacity=CP^2, grows with k) with COUPLING (=reproducing
  value=CH^2, the (n+1)/s(s+2) structure). The finite-closure-symmetry-ch2 paper's L_x(+)E_x split
  resolved it.
- Static screening is the normalized Schur residual of the occupied Green Gram packet. It is not a
  common real-space Z_eff and not the old pole-bearing scalar sum. Dynamic screening is its response-jet relaxation.
- The combinatorial scan established the bare specialization only. It cannot establish the screened
  full-table order.

## Open / next

- 4f region: OPEN COMPUTATION. In the bare fill the 4f block is misplaced and period 6 closes at 72.
  Generate the occupied r_a vectors, evaluate M_F, and then evaluate the screened gamma values for
  6s, 4f, and 5d at the relevant configurations; add Pi_F when relaxation is retained.
- Exact crossover charges (4s/3d near Z=21): direct evaluation of E(n,k); structural inversions
  already correct, exact Z's set by alpha*=3/4.
- First-principles tie of (n+1) to the carrier-line det-multiplicity (have the (1-rho^2)^-2 derivation;
  the L_x^n <-> (n+1) identification via the residual frame factor is the clean statement).

## Method note

`/tmp/ptable_explore.py` (200-combo scan), `/tmp/ptable_verify.py` (winner full fill to Z=90),
`regenerate_tables.py` reproduces the bare tables and verifies the one- and two-response Schur
screening identities. A full-table screened verifier still requires the physical occupied vectors r_a.
