# Independent editorial assessment of round 4

**Decision. Decline at a leading general mathematics journal.** I would encourage a focused submission to *Linear Algebra and its Applications* or a specialist journal in spectral theory. The best result is a concrete answer to a matrix product problem. A single indefinite form works for every length at a fixed nonreal energy. Its equality directions force an alternating order at an exactly specified gap parameter. The argument is elegant and the equality mechanism checks out. The restriction to this one family and to one energy per gap limits the general impact.

## What carries the novelty

[Liverani and Wojtkowski, Proposition 4](https://msp.org/pjm/1994/166-2/pjm-v166-n2-p07-p.pdf#page=8) already give the least expansion coefficient for monotone real symplectic maps. [Guglielmi and Zennaro, §5, especially Theorem 5.2](https://arts.units.it/retrieve/e2913fdd-baa5-f688-e053-3705fe0a67e0/GZ2019_finale.pdf#page=21) give lower spectral radius bounds from antinorms on a common invariant cone. On the imaginary axis, diagonalizing the form in this paper gives precisely the antinorm \(\sqrt{u^2-v^2}\) on \(u\ge |v|\). Add this comparison next to the [Bochi–Morris definition](https://arxiv.org/pdf/1309.0319#page=1). The explicit common form at complex energies, its coefficient dependence, and compatibility of successive equality directions are the distinctions I would emphasize. I found no exact antecedent in this targeted search. Priority remains provisional.

The singular value upper bound, the Floquet interpretation and the elementary logarithmic comparison have little independent novelty. The midpoint calculation is worth keeping as a compact application. The Gaussian integers supply an attractive discrete alphabet. The proofs use only the lengths and elementary facts about their availability. The “critical line” is the real energy axis in a new coordinate. A number theory readership is unlikely to see an arithmetic advance here.

## A stronger theorem available from the same form

The restriction of the equality analysis to the imaginary axis can be removed. For \(w=x+iy,\ y>0,\ x\ne0\), upper equality holds precisely for \(a_j=\nu\) throughout. Lower equality holds for that list and also for the constant list \(a_j=\sqrt{x^2-1-y^2}\) when the radicand is positive. For example \(w=2+i,\ a=\sqrt2,\ m=1\) gives \(\rho^2=5+2\sqrt6\) at the lower bound.

Here is a derivation for the author to check. Put \(r=\sqrt{1+y^2}\). After the basis change of §3.2 use the orthonormal columns \((B,1)^t,(-1,B)^t\) divided by \(\sqrt{2rB}\). The form \(2H/r\) becomes \(J_0=\operatorname{diag}(1,-1)\). The transfer becomes

\[
\begin{pmatrix}BA&\beta\\ \beta & B^{-1}\bar A\end{pmatrix}
=D M_\beta D,\quad
A=\frac{a^2+(r-ix)^2}{2ra},\qquad \beta=\frac{\nu^2-a^2}{2ra}.
\]

Here \(|A|^2=1+\beta^2\), \(p=A/|A|\), \(D=\operatorname{diag}(\zeta,\bar\zeta)\), \(\zeta^2=p\), and \(M_\beta\) replaces \(A\) by \(|A|\) in the displayed matrix. In the real middle factor the upper equality line is the top eigenline of \(M_\beta\). The lower one is the expanding eigenline of \(J_0 M_\beta\), since the equality equation is \((J_0 M_\beta)^2 b=\Phi(\kappa D_a)b\). Their respective slopes \(t\) in \((-1,1)\) satisfy

\[
\beta(1-t^2)=(B-B^{-1})|A|t,\qquad
\beta(1+t^2)=-(B+B^{-1})|A|t.
\]

Each slope is odd and injective in \(\beta\) by monotonicity of \(t/(1\mp t^2)\) and \(\beta/\sqrt{1+\beta^2}\). The incoming slope is \(pt\), the outgoing slope \(+\bar p t\) for the upper bound and \(-\bar p t\) for the lower. Matching moduli forces consecutive lengths to agree or have product \(\nu^2\). A zero slope propagates and gives the constant \(\nu\) list. For distinct reciprocal lengths the phase product \(p(a)p(\nu^2/a)=(r-ix)/(r+ix)\) would have to be real, impossible when \(x\ne0\). For equal lengths and nonzero slope the upper case requires \(p^2=1\), impossible since \(\operatorname{Im} A=-x/a\). The lower case requires \(p^2=-1\), equivalently \(a^2=x^2-r^2\). Matching around the cycle gives the converse since the common line expands at every step. Setting \(x=0\) also recovers both classifications in the manuscript.

## Changes before submission

1. State “unique up to cyclic shift of the lengths” and \(ab>1\) in the abstract. Specify the alternating signed couplings \(-a_j,1\) or explain the sign convention. Keep both imaginary-axis equality claims under one explicit hypothesis until the extension above is incorporated.
2. Place the gap corollary and the value of the lower spectral radius near Theorem 1.1. Spell out that the logarithmic criterion concerns the universal rate \(\log B\). It does not characterize near minimizers at a gap, where the optimum is higher.
3. Shorten §6. For \(m\ge2\), even \(n_j\ge1\) gives \(m^2\Delta>1+\Delta\), so the trace theorem already gives strict separation off the line. One step follows by the displayed square. Retain the experiments if the boundary identity has another use.
4. Move the incidence reconstruction and archive details to a linked companion with a stable identifier. The accurate separation of the paper proofs from archived evidence should survive any shortening. I reviewed the supplied TeX and selected literature, without inspecting the companion or running Lean.
