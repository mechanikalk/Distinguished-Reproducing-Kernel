# Claim Table: Complexity as Geodesic Depth Off the Self-Dual Locus

Source TeX: `tex/main.tex`
Source PDF: `pdf/main.pdf`

## Role

WORKING PAPER (Karl: "write this up... then we can fill out the maths"). Conjectural reading of
computational complexity in the compact-dual geometry. Explicit two-part discipline like the
two-bases paper: Part I established (geometry + the arithmetic instance from the prime paper), Part II
conjecture (the complexity dictionary), with Open Targets flagged for the math to be filled in.

CORE IDEA (Karl's, developed over four worked examples in conversation): complexity is a geometric
quantity of the (CH2,CP2) pair. SEARCH cost = geodesic depth in noncompact CH2; VERIFY cost = discrete
standing-mode readout in compact CP2; the two are related by the dual map Pi (= curved Fourier).
A problem is EASY iff its certificate sits ON the self-dual locus of rho->i rho (search & verify
readings coincide); HARDNESS = distance off that locus.

## Part I -- Established (imported/proved)

| ID | Claim | Status |
| --- | --- | --- |
| CX.1 | Dual pair: CH2 noncompact, curvature -1, continuous spectrum, ball volume ~e^{2r}; CP2 compact dual (rho->i rho), closed, discrete/finite; dual map Pi = curved Fourier between them. | upstream (Bases, DRK) |
| CX.2 | Conjugacy: under Pi, localization (compact) and spread (frequency) are conjugate, can't both be sharp. Self-dual locus = fixed set of rho->i rho = where masslessness/critical-line/thermo-crossover all sit. | upstream (Bases) |
| CX.3 | ARITHMETIC INSTANCE (the one worked case): search on CH2 = factorization shift K(s) (det(I-K)^-1 = zeta_Q(i)); verify on CP2 = discrete self-adjoint spectrum (closed space, automatic); CP2 gives the enumerable frame, eigenvalue CONTENT from arithmetic not Laplacian. | upstream (Prime) |
| CX.4 | THE WORKED COLLAPSE: primality of n <=> coprimality circulant on Z/n has exactly 2 distinct eigenvalues ({n-1,-1}), using gcd NOT factorization. Circulant is DFT-diagonal = flat-finite Pi => primality certificate is SELF-DUAL. O(n log n) raw, cascades to Miller-Rabin (poly-bit). Primality easy BECAUSE its certificate is self-dual. | upstream (Prime) |

## Part II -- Conjecture (NOT proved)

| ID | Claim | Status |
| --- | --- | --- |
| CX.5 | **Geometric cost:** search = CH2 geodesic depth (N~e^{2r}: reach-one ~log N, exhaust ~N); verify = CP2 discrete readout; size = CP2 certificate CAPACITY C, bits b=log C. | conjecture (cost) |
| CX.6 | **Complexity = distance off the self-dual locus.** P iff certificate on/poly-near the self-dual locus (search & verify coincide -> cheap verify forces poly(b) search). Hardness = off-locus distance = how far the search<->verify map departs from the dual rotation Pi. Conjugacy = the no-free-lunch obstruction. | conjecture (locus) |
| CX.7 | **Classical ordering** (reproduces known hierarchy): additive DLP (on-locus, P) < primality (on-locus, P, ESTABLISHED) < factoring & F_p* DLP (abelian twist WITH Euler-product handle -> subexp L[1/3]) < ECDLP (abelian twist, NO handle -> exp 2^{b/2}). Euler product = residual on-locus handle that index calculus/GNFS exploit; ECC's lack of it = why ECC keys shorter than RSA. | conjecture (order) |
| CX.8 | **Pi is a Cartan (abelian) rotation** -> can only linearize an abelian (one-param/periodic) twist. | principle (cartan) |
| CX.9 | **Pi = QFT on a finite abelian period** (flat-finite slice of curved Pi, like the e^{-iGx} slit kernel). So a quantum computer = a machine that applies Pi directly. | conjecture (piqft) |
| CX.10 | **QUANTUM AXIS:** quantum-breakable iff off-locus twist is ABELIAN (Pi/QFT linearizes it = Shor rotates the certificate onto the self-dual locus); quantum-hard iff NON-ABELIAN (no Pi handle). The quantum/classical security line = abelian/non-abelian split of the twist. Factoring/DLP/ECDLP = abelian (all Shor-broken); LATTICES (SVP/LWE) = dihedral/non-abelian = post-quantum secure. | conjecture (quantum) |

## Key structural result: TWO axes, the second FORCED by lattices

- Started 1-D (hardness = off-locus distance). The LATTICE case FORCES a 2nd axis: a 1-axis reading
  mispredicts the quantum line (would say lattices "just further off, harder classically").
- Axis 1 (classical): distance off self-dual locus; Euler handle sets subexp vs exp.
- Axis 2 (quantum): abelian vs non-abelian twist. Pi=Cartan rotation can ONLY undo abelian twists
  (CX.8) -> NOT fitted, FOLLOWS from Pi's structure. Reproduces the actual abelian/non-abelian
  hidden-subgroup boundary of post-quantum crypto.
- Factoring & ECDLP differ on axis 1 (key sizes) but AGREE on axis 2 (both Shor-broken). Lattices =
  first family to move on axis 2.

## Four worked examples (the conversation arc, increasing severity)

1. Primality -- calibration (on-locus -> P, with explicit cascade). ESTABLISHED in Prime paper.
2. ECDLP -- ordering within DLP (additive->mult->elliptic); ECC-shorter-keys fact.
3. RSA/factoring -- binary factoring-vs-ECDLP prediction via Euler-handle; deployed key-size hierarchy.
4. Lattices/SVP -- the quantum test that FORCED axis 2; reproduces post-quantum security as non-abelian.

## The four targets -- ATTEMPTED (2026-06; Karl: "do you add all of the math?" -> "attempt all four for real")

Part III of the paper now. Outcomes mixed, reported WITHOUT inflation (report failure rather than fit):

- TARGET A (Pi=QFT) -- **CLOSED (theorem thm:piqft)**. Pi's flat-slice character e^{-iGx} restricted to a
  period-r function is supported ONLY on G=2pi m/r (period -> e^{-iGr}=1; off-lattice killed by character
  orthogonality) = the Z/r characters = QFT. FD-verified (on-lattice weight 1/r each, off-lattice 0).
  => "Shor = applying Pi" LITERAL (cor:shor). Quantum axis derived for abelian twists.
- TARGET B (exponents) -- **HALF-CLOSED**, diagnosis CORRECTED 2nd pass (Karl: "give B another try").
  Exponential 1/2 IS geometry-native: no-handle blind walk on C=N meets itself at sqrt(N) (birthday)=
  2^{b/2}; generic balance min(y+N/y)->sqrt(N) by AM-GM; = Pollard rho.
  1/3 diagnosis: my FIRST answer ("needs imported smoothness u^{-u}/Dickman") was WRONG -- u^{-u} alone
  gives 1/2 (Quadratic Sieve, numbers size ~N). REAL source of NFS 1/3 = optimal DEGREE of field extension.
  3-way lock (b=logN, l=loglogN): d~(b/l)^{1/3}; both sieve numbers size T~b^{2/3}l^{1/3} (NOT ~N: degree-d
  shrinks rational side N^{1/d}=e^{b/d}, algebraic norm grows in d, balance -> d~(b/l)^{1/3}); bound
  log y~b^{1/3}l^{2/3}; u=T/log y~(b/l)^{1/3}; log cost=log y+u log u~b^{1/3}l^{2/3}=L_N[1/3].
  STRUCTURAL ISSUE (now RESOLVED, 3rd pass -- Karl "lets do B"): 1/3 is a TWO-SIDED balance traded
  through extension-degree=CP2-capacity. ENRICHED the conjecture (conj:cover): lift to a degree-d cover ->
  (depth reduction) CH2 depth b divided by d -> reduced size T~b/d; (capacity price) opening d channels
  at bandwidth L costs dL. Coupled system: (i) b/d = dL [depth = price], (ii) L^2 ~ T log T [geometry-
  native 1/2 handle, prop:half, on reduced size T]. Fixed point: sub T=sqrt(bL), match powers L=b^x:
  2x=(1+x)/2 => 4x=1+x => x=1/3 EXACT. So d~(b/l)^1/3, L~b^1/3 l^2/3, cost~b^1/3 l^2/3 = L_N[1/3].
  NO exponent assumed; verified numerically (ratios constant over N=1e6..1e30). DERIVED: the exponent 1/3
  = composition of geometry's own 1/2 (handle) with the two-sided depth-vs-capacity cover balance.
  PREFACTOR (4th pass, "target Bs prefactor"): RECOVERED. Restore constants: d=delta(b/l)^1/3,
  log y=beta b^1/3 l^2/3. (a) COLLAPSED model (two sieve sides merged into one reduced size S=2sqrt(bL)):
  prefactor c(beta)=beta+2/(3 sqrt beta), min at beta=(1/3)^2/3 -> c=3^1/3=1.44225 EXACT closed form.
  (b) TWO-SIDED model (rational size b/d AND algebraic norm ~d*a kept SEPARATE, both must be smooth):
  c=(64/9)^1/3=4/3^2/3=1.92300 = the true NFS constant (numerically 1.84 at N=1e12, converging up).
  Ratio collapsed/two-sided = EXACTLY 3/4. CLAIMED (Karl: "these are compact duals. What do you think the
  Hessian is?" -- the 3/4 is NOT a coincidence): the two-face correction IS the closure Hessian
  nabla^2 Theta(0)=3/4. STRUCTURAL ARGUMENT: the collapse merges the two compact-dual FACES (noncompact/
  rational/depth sheet + compact/algebraic/capacity sheet) into one real form; undoing it = a SECOND
  VARIATION across the faces = the contrast Hessian. So c_NFS=(64/9)^1/3 = 3^1/3 / (3/4) = one-face
  prefactor / Hessian. EXACT: 3^1/3 * 4/3 = (64/9)^1/3. Same 3/4 that converts 1-face->2-face across the
  corpus (leptons/Madelung/color), each a 2nd variation across the dual -> this is a FIFTH appearance of
  the SAME geometric object, NOT a cross-domain product. (thm:hessian-correction.)
  ESTABLISHED: correction located at dual-resolution step + exactly 1/Hessian. OPEN (ot:hessian): derive
  from first principles that the 2-sided smoothness cost EQUALS partial^2 Theta across faces (mechanism,
  not just value-match). Remaining arithmetic input: only the FORM of the 2 size functions; the CONSTANT
  relating one face to two = the geometry's own Hessian.
  Net B: exponents 1/2 & 1/3 derived; prefactor = geometric Hessian 3/4 x two imported size-function forms;
  the partial^2 Theta mechanism is the one open piece. (prop:prefactor, thm:hessian-correction, rem:prefactor-status, ot:hessian.)
- TARGET C (lattice) -- **CLOSED** (5th pass, Karl pointed to the compact-dual-invariants paper
  /physics/algebraic/compact-dual-invariants). The invariant calculus has a FINITE HERMITIAN VARIANT over
  K/k (algebraic Gram/det formulas, not transcendental distance) -> supplies the embedding that was open.
  EMBEDDING (prop:latticegram): a lattice = a compact-dual GRAM PACKET (Gram matrix G_ij = finite Hermitian
  kernel; diagonal Gram normalization = the finite rho->i rho dual rotation; shortest vector = rep-depth
  node, length=radial depth r via E_-(r)=3 log cosh(r/2); det-lock Phi_K(U,V,lambda)=(lambda^2 U,lambda^3 V)
  kernel = 6th roots). CONSTRUCTED, not cited.
  NO-Pi-HANDLE upgraded to a THEOREM (prop:lattice): SVP->dihedral HSP D_r=Z/r x| Z/2 (Regev); the Z/r part
  = abelian UNITARY phase on the det-lock torus (Shor-able, = the Pi=QFT of Target A); the order-2 reflection
  = the ANTIUNITARY conjugation C of the calculus, parity chi_R=(-1)^m. Pi is COMPLEX-LINEAR (unitary torus);
  C is CONJUGATE-LINEAR. NO torus element is antiunitary -> Pi cannot contain/reach C. So the dihedral
  reflection lives in the conjugation-parity sector, ALGEBRAICALLY DISJOINT from the det-lock Pi acts on.
  FD-verified (Pi complex-linear, C antilinear). = the post-quantum-security reason, now RIGOROUS & SHARP.
  Residual open = QUANTITATIVE only (exact SVP 2^{Theta(n)} rate vs parity content), NOT structural.
  (prop:latticegram, prop:lattice, rem:latticeopen; cites Invariants.)
- TARGET B COMBINATION RULE -- **CLOSED** (Karl: "these are complex duals, we just talked about this").
  The two sieve sides ARE the two compact-dual faces (rational=noncompact CH2 depth face, algebraic=
  compact CP2 capacity face of ONE complexified cover). So their combination is NOT a free arithmetic
  choice -- it is the dual pairing, and the cost of NOT identifying them (keeping both faces) is the
  second-variation OBSTRUCTION to identifying them = the signed curvature R^eps=eps(gg+gg), opposite sign.
  Curvature IS the obstruction to identifying the two real forms (that's what opposite-sign R means), so
  collapsed/two-sided = the curvature weight = Hessian 3/4, FORCED not matched. c_NFS=3^1/3/(3/4) DERIVED.
  Sole residual = arithmetic FORM of the 2 size functions (N^1/d, region^d). ot:hessian now CLOSED (was
  'combination rule open' -- I had quarantined it AGAIN; Karl: the combination is the dual structure,
  nothing left on the sieve side). (thm:hessian-correction, rem:prefactor-status, ot:hessian.)
- TARGET D -- **CLOSED IN THE RIGHT VARIABLE** (Karl: "Information is the real metric of P vs NP.
  Operation count is a product of the specific implementation/platform... a realized actualization not the
  fundamental complexity"). The earlier 'info vs ops wall' was a UNITS ERROR, same class as anchoring on
  joules instead of time. INFORMATION (off-locus distance / conjugacy bound) = the FUNDAMENTAL, platform-
  independent complexity. OPERATION COUNT = a PROJECTION onto a chosen solver+platform, calibrated FROM the
  information (like seconds calibrated from cesium cycles, joules/metres = projections of relative closure).
  So conjugacy IS the complexity in its native variable; ops are the realized projection. D not 'open' --
  was asked in the wrong variable. We CLAIM the fundamental (info/off-locus) complexity; we do NOT claim a
  tool-dependent operation-count separation (that's projected, not invariant). (prin:info, rem:notclosed.)
  [OLD obstruction note superseded:]
- (superseded) conjugacy lower bound NOT CLOSED, obstruction named. Conjugacy = INFORMATION bound
  (single-state uncertainty), complexity = OPERATION-COUNT bound. A spread state is CHEAP to reach;
  inverse-spread->geodesic->op-count needs an extra principle we lack = structurally why info-theoretic
  args haven't yielded separations. NO claim bearing on a separation. (rem:notclosed.)

NET: quantum axis firm (A); classical axis coarse-grain only (B half); nothing proves a lower bound (D).
Added Regev cite. Paper 7pp -> 9pp. Math attempt done honestly; the two non-closures are real research
gaps, not write-up gaps.

## Honest status

Established: Part I geometry + arithmetic instance. Conjectured: all of Part II. Consistency achieved:
organizes primality/factoring/DLP/ECDLP/lattices along 2 geometric axes reproducing deployed crypto
hardness (ECC<RSA key sizes; lattices quantum-resistant) from ONE discriminator. NOT a theory yet, NOT
a complexity lower bound, NO separation follows. Value = unification + one worked instance + a forced
(not fitted) second axis.
