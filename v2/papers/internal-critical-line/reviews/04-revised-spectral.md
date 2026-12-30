# Referee report on Sharp Growth of Jacobi Transfers and Finite Prime Traces

Round 4, frozen TeX source with SHA-256 prefix `d6b6e0f7110f26e8`.

**Recommendation — minor revision.** I find the spectral theorems correct as stated. The strongest case for publication in a specialist journal is the explicit lower product estimate together with the cyclic classification of equality and the resulting exact minimum for a gap in the allowed lengths. The trace bound by itself has a short weighted-shift proof. The midpoint and band results give useful interpretations of the transfer calculation. I would keep these distinctions clear in presenting the contribution.

## Independent checks

- In §2 the current is positive on the expanding solution. Completing the square gives the stated exact gain. Vanishing of every defect forces \(a_j^2=1+|w|^2\), and saturation of the reverse triangle inequality independently requires a purely imaginary period multiplier. The constant-cell formula and the norm-five examples meet both requirements.
- In §3 the two defect rows have determinant \(-iB(a-\nu^2/a)\). This gives the stated pencil, including the factor \(y^2/(1+y^2)\). Its larger root gives a positive semidefinite difference by the bottom-right entry test. The ordinary singular-value estimate and the logarithmic comparison are valid, including for unbounded lists at fixed nonreal energy.
- For \(w=iy\), equality of the product forces equality at each cell. The unequal absolute eigenvalues of \(JS(a)\) and the injective direction ratio for a fixed positive input force the next coefficient, including at the cyclic join. Repeating the reciprocal pair realizes the lower bound. The common top eigenvector argument for the upper bound is sound.
- At fixed height the lower product estimate forces \(a_j-\nu\to0\) for every cell of a minimizing sequence approaching the universal bound. When \(|x|\to\infty\), the cancellation in \(\nu^2-w^2\) keeps \(T(\nu)\) bounded, so the fixed-length product comparison is justified. The phase at infinity gives the claimed parity distinction, including nonattainment for one step.

## Requested changes

1. **Abstract, lines 58–67.** Say “couplings \(-a_j,1\) with \(a_j>0\)” or “coupling magnitudes.” Explicitly scope **both** equality statements to the positive imaginary axis. For \(w=1+i\) and \((a,b)=(1,3)\), one has \(ab=\nu^2\) and both lower factors equal \(q\) with \(q+q^{-1}=8\). Yet \(\tau/R=2-8i\) has modulus \(\sqrt{68}>8\), so \(\rho>q\). State that the gap has allowed endpoints \(a<b\) with \(ab>1\), and that the minimizer is unique up to cyclic shift. The theorem and corollary already have the right hypotheses.
2. **Least expansion, lines 158–160 and 467–471.** To justify this description for all nonreal energies, explicitly check that the kernel at the larger root meets the positive cone. For \(D_a>0\), \(C-B^2H\) is positive definite, so every nonzero kernel vector \(b\) of \(C-qH\) satisfies \((q-B^2)b^*Hb>0\). For \(D_a=0\), the two rows are dependent and \(b=(iB,1)^{\mathsf t}\) has \(b^*Hb=B+y(B^2-1)/2>0\). This proves attainment of the one-cell quotient.
3. **Basis changes, lines 114 and 492–502.** Write the two conjugations explicitly as \(D T D^{-1}\) for \(D=\operatorname{diag}(1,w)\) and \(U^*TU\) for \(U=\operatorname{diag}(i,1)\). This avoids a possible reversal of the off-diagonal signs.

I also checked the later midpoint, separation, band and one-period arguments and found no further mathematical obstruction. This report does not certify priority, the external reconstruction theorem, or the Lean archive.
