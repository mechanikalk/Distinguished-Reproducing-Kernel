# What the projective cubic relation says about a rational point

**The relation holds for every scalar.** Let \(E/\mathbb F_p\) be P-256, \(n=\#E(\mathbb F_p)\), \(t=p+1-n\), \(G\in E(\mathbb F_p)\), and \(Q=[k]G\). We use the [NIST domain parameters](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21) and the [Frobenius fixed-point characterization](https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf#page=1).

## Restricting the identity

The quadratic relation for Frobenius \(\pi\) gives \(\pi^3=(t^2-p)\pi-ptI\). Since \(\pi(Q)=Q\), the resulting constraint on \(Q\) is
\[
 [(t^2-p)-pt-1]Q=[-(t+1)n]Q=O.
\]
This is true for every \(k\). Reducing a coefficient modulo 81 describes its 3-adic behavior. The rational point group has a different order, and the original identity already vanishes there.

This persists at every power. Write \(X^j=a_j+b_jX\) modulo \(X^2-tX+p\). The coefficients start at \((1,0)\) and satisfy
\[
 a_{j+1}=-p b_j,\qquad b_{j+1}=a_j+t b_j,\qquad
 (a_{j+1}+b_{j+1}-1)=(a_j+b_j-1)-nb_j.
\]
Induction gives \(a_j+b_j\equiv1\pmod n\) for every \(j\), including all the powers indexed by \(3^r\).

## Why the trace sign matters

The earlier congruence \(t^2-p\equiv4(n-7)\pmod{81}\) used both \(p\equiv4\pmod{81}\) and \(n\equiv7\pmod9\). The latter is extra information about the selected curve. The scale-independent quantity \(t^2/p\) alone cannot distinguish \(t\) from \(-t\).

For a nonsquare \(d\in\mathbb F_p\) and \(\alpha^2=d\), the [quadratic twist](https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf#page=5) \(dy^2=f(x)\) identifies with \(y^2=f(x)\) by \((x,y)\mapsto(x,\alpha y)\). Because \(\alpha^p=-\alpha\), the transported Frobenius differs by a sign. Thus Frobenius induces identical projective actions and identical conjugation actions on the two torsion modules in matching bases. The orders are \(p+1-t\) and \(p+1+t\), with respective residues 61 and 30 modulo 81 for this field and trace. The signed group order is not recovered from the projective action alone.

## Scope and verification

[PrimeFrobeniusFixed](PrimeFrobeniusFixed.lean) proves the factorization, power recurrence, divisibility, action on every scalar multiple of a fixed point, sign symmetry and numerical residues. [PrimeProjectiveSolinas](PrimeProjectiveSolinas.lean) includes the modulus, group order and background congruences. The identification of Frobenius on the curve and the twist is a mathematical input. The Lean proofs require the stated fixed-point and annihilator hypotheses. No timing benchmark or general complexity lower bound is claimed.

Run with Lean and Mathlib v4.29.1.

~~~sh
lake exe cache get
lake build
~~~

