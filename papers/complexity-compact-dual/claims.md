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

## Open Targets (the math to fill in -- Karl: "fill out the maths")

- OT.1 (exponents): derive L[1/3] (Euler handle) and 2^{b/2} (no handle) from a QUANTITATIVE off-locus
  distance. Ordering matched, exponents 1/3 & 1/2 NOT derived from geometry. <-- most concrete next.
- OT.2 (Pi=QFT): prove Pi restricted to a finite abelian period = the QFT (flat-slice argument like the
  e^{-iGx} kernel). Would make "Shor = applying Pi" a theorem, not analogy.
- OT.3 (conjugacy lower bound): promote conjugacy from moral no-free-lunch to an actual geodesic lower
  bound (off-locus distance -> search length). The step that would bear on a real separation.
- OT.4 (sector embeddings): exhibit the actual CH2/CP2 embedding for a non-arithmetic family (lattices),
  the way Prime exhibits Gaussian-rational nodes. Lattice "twist=non-abelian" rests on SVP->dihedral-HSP
  + identifying non-abelian-HSP with non-Cartan-twist: motivated, not constructed.

## Honest status

Established: Part I geometry + arithmetic instance. Conjectured: all of Part II. Consistency achieved:
organizes primality/factoring/DLP/ECDLP/lattices along 2 geometric axes reproducing deployed crypto
hardness (ECC<RSA key sizes; lattices quantum-resistant) from ONE discriminator. NOT a theory yet, NOT
a complexity lower bound, NO separation follows. Value = unification + one worked instance + a forced
(not fitted) second axis.
