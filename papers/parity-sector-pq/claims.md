# Claim Table: A Parity-Sector Construction Target for Post-Quantum Cryptography

Source TeX: `tex/main.tex`  Source PDF: `pdf/main.pdf`

## Role

CONSTRUCTION-TARGET note (4pp), NOT a scheme. Karl: "is there a clean efficient way to get small pq algo"
-> spec the determinant-lock compression concretely. Derives a PQ design PRINCIPLE + one concrete
construction SHAPE from the complexity paper [[complexity-from-compact-dual]], plus the verified
sector-decoupling lemma + an explicit list of reduction obligations. Explicitly: compass, not blueprint.

## Claims

| ID | Claim | Status |
| --- | --- | --- |
| PQ.1 | **Design principle:** carry the secret in the antiunitary conjugation-parity sector (chi_R=(-1)^m, outside the unitary torus Pi=QFT acts on); minimize abelian phase/period/group-action substructure (each = a Pi handle = Shor surface). | principle (parity) |
| PQ.2 | **Structured-lattice smallness is the wrong small:** rings/modules (Ring/Module-LWE) = abelian multiplicative handle = the Euler-product-type Pi handle; smallness & abelian exposure from the SAME structure, so compression enlarges the Pi-reachable surface. Get size from a DIFFERENT sector than hardness. | remark (rings) |
| PQ.3 | **DECOUPLING LEMMA (verified):** torus T (det-lock quotient = size) and conjugation C (parity = hardness) are dihedrally entangled (C T C^-1 = T^-1, NOT a direct product), BUT the quotient map by T is C-equivariant (C sends a phase-coset to its inverse coset), so the parity class DESCENDS to the compressed quotient intact. Compression preserves hardness. FD-stress-tested. The C T C^-1=T^-1 entanglement IS the dihedral D_r=Z/r x| Z/2 of SVP -> the FEATURE (no Pi handle on the parity class), not a bug. | lemma (decouple) |
| PQ.4 | **Candidate shape (PSGE):** object = stable compact-dual Gram packet (Invariants paper); PUBLIC KEY = packet mod determinant-lock Phi=(lambda^2 U,lambda^3 V), Z6 kernel -> publish projective invariants (cyclic phases, Schur residuals, rank-3 cubic moduli) = compression [BUILT for size]; SECRET = parity class bar-C [BUILT descent, OBLIGATION hardness]; ENC/DEC = Schur-residual ciphertext carrier + torus phase mask, parity-holder strips mask via C T C^-1=T^-1 [OBLIGATION]. | definitions (packet/pk/sk/enc) |
| PQ.5 | **What's clean:** size (torus quotient) & hardness (parity class) in DIFFERENT sectors, compression preserves parity (PQ.3) -> unlike Ring-LWE, shrinking key doesn't grow Pi-surface; NO ring/module/group-action added for efficiency; hardness = dihedral/parity, no Pi handle. | section |

## Reduction Obligations (NOT discharged -- the substance of a real scheme)

- OB.1 hardness: recovering the parity class from public invariants == a standard lattice problem (worst-case approx SVP/SIVP).
- OB.2 correctness: C-unmasking recovers the Schur residual exactly, with a working noise regime.
- OB.3 security: IND-CPA/CCA reducing to OB.1.
- OB.4 quantum-beyond-Pi: no-Pi-handle != no quantum attack; resist non-QFT quantum (quantum sieving/collision).
- OB.5 SIZE: actual key/ciphertext bits + op counts = PROJECTED quantities the framework does NOT natively give (Target D). 'small/efficient' is an aspiration (no ring overhead, secret=one parity class) until OB.5 met.

## Honest status

ESTABLISHED: principle (PQ.1), decoupling lemma (PQ.3, verified), construction shape (PQ.4, ingredients
marked built/obligation). NOT established: the entire obligation list OB.1-5 = the substance of a scheme.
Compass + precise target, offered to be attacked/refuted; NOT a claim of a working/small/secure PQ algo.
The framework tells you WHAT SECTOR to build in; it cannot give the scheme's size or prove its security
(info-is-fundamental / ops-is-projection, per the complexity paper Target D).
