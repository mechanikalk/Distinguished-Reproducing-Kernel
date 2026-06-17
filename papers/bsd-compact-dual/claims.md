# Claim Table: BSD Rank Equality as a Compact-Dual Conjunction

Source TeX: `tex/main.tex`  Source PDF: `pdf/main.pdf`

## Role

Note (4pp). Karl's intuition: "that last paper [PQ] might say something about Swinnerton-Dyer", then
"the paper before [the complexity/P-vs-NP paper] already has the answer", then "the rank is forced
because they are compact duals." Reads the BSD RANK EQUALITY as the SAME conjunction template as RH
(prime paper). Rank-equality only; refined formula ingredients located but NOT claimed (Karl: do 1 but
read 2 first).

## Claims

| ID | Claim | Status |
| --- | --- | --- |
| BSD.1 | **Two ranks:** r_MW = rank E(Q) = # free (infinite-order) generators = ARITHMETIC rank, noncompact CH2 face. r_an = ord_{s=1} L(E,s) = order of vanishing at the central point = ANALYTIC rank, compact CP2 face (central point = symmetry-fixed = self-dual locus). | definitions |
| BSD.2 | **Rank on the two faces is ONE rank** (upstream, Invariants paper): packet rank = dim of span; compact face rank-drop = vanishing minors (degeneration strata); noncompact face = inertia (p,q,z) with realizability constraints. Same rank read two ways. | upstream (rank) |
| BSD.3 | **Free abelian generators = off-locus rank** (Complexity paper): torsion = self-dual (finite, on-locus); each free infinite-order generator = an independent OFF-locus direction. So r_MW = off-locus rank of the noncompact face. | proposition (offlocus) |
| BSD.4 | **THE CLAIM -- BSD rank equality as compact-dual conjunction:** (CH2) arithmetic restriction: noncompact off-locus rank = r_MW. (CP2) spectral restriction: compact-face degeneration order at the self-dual locus = vanishing order of the packet determinant = L(E,s) = r_an. The two faces carry ONE rank (BSD.2) => r_MW = r_an, FORCED (compact duals), EXACTLY the RH conjunction template (prime paper: zeros=eigenvalues [CH2] & eigenvalues subset critical line [CP2], one self-dual operator). RH confines a locus; BSD counts a rank; both = noncompact-arithmetic quantity = compact-spectral quantity because the faces are compact duals. | conjecture (bsd) |

## What is forced vs assumed

- FORCED (given the realization): the rank equality. BSD.2 is a theorem of the calculus; once curve
  arithmetic = noncompact face and L(E,s) = compact face, the two ranks are one. = "forced because
  compact duals" (Karl).
- ASSUMED / OPEN (ot:realize): the ELLIPTIC NODE REALIZATION -- construct a transfer/Gram operator (finite
  Hermitian variant) whose compact-face determinant IS L(E,s) (analogue of det(I-K(s))^-1 = zeta_Q(i) in
  the prime paper) and whose noncompact off-locus rank is r_MW. For zeta_Q(i) this is CONSTRUCTED; for
  L(E,s) it is NOT. This is the one open construction the conjunction rests on.

## Refined BSD (leading coeff) -- ingredients LOCATED, NOT derived (sec:refined)

L^(r)(E,1)/r! = #Sha * Omega * Reg * prod c_p / (#E_tors)^2.
- Regulator Reg = Gram det of height pairing -> SLOT: signed volume form / Kähler-Gram volume packet. Not derived.
- Torsion #E_tors -> SLOT: the determinant-lock Z6 finite kernel. Groups not matched.
- Tamagawa prod c_p -> SLOT: per-node local packet data. Not derived.
- Real period Omega -> SLOT: the signed volume form normalization c_nu.
- **Sha (Tate-Shafarevich) -> NO compact-dual handle found.** Honest gap; same kind of global obstruction
  that makes refined BSD hard. => refined BSD NOT claimed.

## Honest status

CLAIMED: the rank equality r_MW=r_an as a forced compact-dual conjunction (given the realization), by the
RH template. OPEN: the elliptic node realization (ot:realize) anchoring the compact face to L(E,s). NOT
claimed: the refined leading-coefficient formula (4 of 5 ingredients have slots; Sha has no handle).
Same discipline as the RH paper: a forced conjunction of an arithmetic (noncompact) and a spectral
(compact) restriction on one self-dual object; the realization is the analogue of the node operator.
