# Independent equality check, round 5

**Verdict.** Theorem 1.1 is correct for every nonreal energy in its stated field. Both equality classifications are exhaustive and sufficient. No changes are required.

I checked `tmp/pdfs/round5/finite-prime-traces.tex` (SHA-256 `62d6a5601498f1f04c5a51dc1658a881b9de42ca140e841f4f56aa21a6cee02e`) by direct calculation. This is a mathematical review without Lean replay.

* The balanced identity and the row determinant give the stated pencil. The larger root gives a positive semidefinite difference with a positive incoming equality line. This includes \(D_a=0\). The squared singular values give the upper bound. Positive incoming values force equality at every step when the product bound is sharp.
* The displayed basis gives \(V^*HV=rJ/2\) and the stated factorization \(UC_\beta U\). The upper equality line comes from \(C_\beta\), the lower from \(JC_\beta\). Their slope equations are correct. Each preferred slope has modulus less than one and is an odd injective function of \(\beta\). The input and output slopes are \(pt\) and \(\epsilon\bar p t\). Cyclic matching also suffices because the resulting line has positive form value and multiplier modulus greater than one.
* Zero slope forces all lengths to equal \(\nu\). Otherwise adjacent lengths coincide or have product \(\nu^2\). For \(x=0\), the two signs give precisely constant lists above and reciprocal neighbors below. For \(x\ne0\), reciprocal neighbors would require the nonreal number \((r-ix)/(r+ix)\) to equal a sign. Constant nonzero slopes require \(p^2=\epsilon\). Since \(\Im A=-x/a\), only the lower sign works, exactly when \(a^2=x^2-1-y^2>0\). Conjugation covers the lower half-plane. Real energies lie outside the theorem.

The abstract, Gaussian prime example, alternating minimizers, lower spectral radius and logarithmic rate agree with this result. The fixed-height argument correctly distinguishes equality in the trace bound from equality in the lower product. In particular the exceptional constant length has \(D_a>0\) and cannot attain the universal trace bound.
