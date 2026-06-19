# Claim Table: Compact-Dual BSD Rank Equality

Source TeX: `tex/main.tex`  Source PDF: `pdf/main.pdf`

## Role

This paper states the Birch--Swinnerton-Dyer rank equality as a compact-dual
packet rank statement.  The compact dual object is `CH2/CP2`.  For an elliptic
curve `E/Q`, the noncompact presentation carries the Neron--Tate height packet
on the free part of `E(Q)`, and the compact presentation carries the Frobenius
transfer packet whose Euler determinant is `L(E,s)`.

The refined leading-coefficient formula is not used as an input to the rank
argument.  Its factors are located after the rank theorem.

## Claims

| ID | Claim | Status |
| --- | --- | --- |
| BSD.0 | The abstract pair modulus is a coordinate-free packet operation: on continuous complex-hyperbolic data it gives `eta_-(z,w)=cosh^2 d_CH(z,w)`, and on the arithmetic local node `E x Spec Z_p` it gives the local height pairing `lambda_p`. This does not identify the underlying topologies. | Definition `pairmodulus`, remark |
| BSD.1 | Arithmetic rank is `r_MW = rank E(Q)`, the number of free Mordell--Weil generators. | Definition |
| BSD.2 | Analytic rank is `r_an = ord_{s=1} L(E,s)`, the central degeneration order. | Definition |
| BSD.3 | The noncompact height packet is formed on the free quotient `E(Q)/E(Q)_tors`; the Neron--Tate pairing is positive definite there, while torsion belongs to the finite on-locus sector. | Proposition `torsion` |
| BSD.4 | For a Hermitian packet, `rank A = dim U - dim rad_h(U)`. In the nondegenerate rank sector, Gram rank equals span dimension; with a radical, the radical is the degeneration dimension. | Lemma `gram-rank` |
| BSD.5 | Compact-dual packet rank is read by determinantal degeneration in the compact presentation and by inertia/rank in the noncompact presentation. | Theorem `packet-rank` |
| BSD.6 | The elliptic transfer packet `K_E(s)` is built from Frobenius blocks with eigenvalues `alpha_p p^{-s}` and `beta_p p^{-s}`. Its Euler determinant satisfies `det(I-K_E(s))^{-1}=L(E,s)`. | Definition `ellop`, theorem `elldet` |
| BSD.7 | Hasse normalization factors each Frobenius block as `K_{E,p}(s)=p^{1/2-s} Phi_p`, where `Phi_p` is a compact unitary phase block and `p^{1/2-s}` is scalar depth. | Definition `normalized`, theorem `phase-depth` |
| BSD.8 | The compact degeneration rank of the elliptic packet equals `r_an`; determinant order is the invariant spectral quantity, with semisimple multiplicity as a finite-packet reading. | Definition `compact-rank`, corollary `compact-rank`, spectral multiplicity remark |
| BSD.9 | The Neron--Tate height packet has rank `r_MW`, and its determinant is the regulator in a Mordell--Weil basis. | Theorem `heightrank` |
| BSD.10 | The global height Gram matrix is the canonical local assembly of local height slices, not an ad hoc sum. | Proposition `local-assembly` |
| BSD.11 | At each prime `p`, the local height slice and the local Euler factor are evaluations of the same local node `E x Spec Z_p`. | Lemma `onenode` |
| BSD.12 | The compact-dual BSD rank equality is `r_MW = r_an`. | Theorem `bsd` |

## Refined Factors

The paper locates the refined BSD factors but does not use the refined formula
to prove the rank equality.

| Factor | Compact-dual location |
| --- | --- |
| `Reg(E)` | Noncompact Gram determinant `det A_-`. |
| `#E(Q)_tors` | Finite on-locus determinant-lock sector. |
| `Omega_E` | Archimedean volume normalization of the elliptic packet. |
| `prod_p c_p` | Local volume defects at bad-reduction nodes. |
| `#Sha(E)` | Locally trivial singlet obstruction sector. |

The refined section now records the three evaluations of the
Tate--Shafarevich term: geometric torsor, Selmer null-radical direction, and
regulator volume index.

## Current Status

The manuscript has been rewritten into the compact-dual object language used in
the Yang--Mills paper.  The theorem spine now states the object, packet,
compact evaluation, noncompact evaluation, and rank identity directly.  The
packet rank lemma explicitly accounts for radicals, which is necessary for the
indefinite noncompact presentation.
