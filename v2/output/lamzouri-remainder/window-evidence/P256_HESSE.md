# Moving through the P-256 Hesse pencil

**There is a three-cycle of distinct isomorphic cubics. It returns each point to itself.** The common 3-torsion also carries a genuine order-three automorphism. These two facts do not induce a nonidentity order-three endomorphism of P-256.

Let \(k=\mathbb F_p\), let \(E/k\) be P-256 with origin \(O\), and write \(n=\#E(k)\) and \(t=p+1-n\). We take the [NIST parameters and prime group order](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21) as given. The notation \(E[3]\) refers to the nine geometric points killed by three. Only \(O\) is rational over \(k\).

## 1. Two maps that agree on every flex

Write \(\pi\) for the \(p\)-power Frobenius endomorphism. The [characteristic equation](https://www.jmilne.org/math/Books/EC2.pdf#page=222) is \(\pi^2-[t]\pi+[p]=0\). For P-256,
\[
 p\equiv t\equiv1\pmod3,\qquad p+1+t\equiv3\pmod9 .
\]
The first congruences give \(\pi^2=\pi-1\) on \(E[3]\). On \(E(k)\), Frobenius fixes every point. Thus the same flex data have two very different algebraic extensions.

| Endomorphism | On the nine geometric flexes | On every rational point \(P\) |
|---|---|---|
| \(\pi^2\) | \(\pi-1\) | \(P\) |
| \(\pi-1\) | \(\pi-1\) | \(O\) |
| \(-\pi\) | Inverse of the common action above | \(-P\) |

The first two rows alone disprove uniqueness of a return map inferred from the flexes. More generally, for each fixed \(r\), any two algebraic endomorphisms \(f,g\) can be combined by integer coefficients into one agreeing with \(f\) on \(E[3^r]\) and with \(g\) on \(E[n]\). This is the Chinese remainder theorem since \(3\nmid n\). It applies separately at each finite level.

## 2. A genuine motion between three different cubics

Use the normalized Hesse pencil
\[
 F=Y^2Z-X^3+3XZ^2-bZ^3,\quad
 H=-9X^2Z+9bXZ^2+3XY^2-9Z^3,\quad
 E_\lambda:\ H+\lambda F=0 .
\]
The member at infinity is \(E\). The member at zero is the Hessian, isomorphic over \(k\) to the earlier companion \(v^2=u^3+bu^2+u\). The smooth members share the nine flexes as an additive group with the same Weil pairing. See [Anema, Top and Tuijp, §§2–5](https://www.math.rug.nl/~top/HessePencil.pdf#page=4).

**Why the common action has order three.** On \(E[3]\), Frobenius has characteristic polynomial \((X+1)^2\). If its action were \(-I\), then the matrix of \(\pi+1\) on the 3-adic Tate module would be divisible by three. Its determinant \(p+1+t\) would be divisible by nine, contradicting the residue above. Consequently \(U=-\pi|_{E[3]}\) is nonidentity, \(U^2+U+I=0\) and \(U^3=I\). It fixes three geometric flexes and cycles the other six in two triples.

**Why it moves the curve.** The determinant of \(U\) is one and it commutes with Galois. By [Anema, Top and Tuijp, Propositions 6.1, 6.2 and 7.1](https://www.math.rug.nl/~top/HessePencil.pdf#page=6), a plane projectivity \(A\) induces this action on the flexes. Four of the flexes form a projective frame, so the extension is unique. This gives both Galois descent to \(k\) and \(A^3=1\). The cubics through the nine base points form the pencil, so \(A\) permutes its members. It fixes \(O\).

P-256 has \(j\ne0,1728\). Its [origin-preserving automorphisms](https://math.mit.edu/classes/18.786/2024/LectureNotes21.pdf#page=2) over the algebraic closure are exactly \(\pm1\). Therefore \(A\) cannot preserve \(E\), because its restriction to the flexes would have to be a sign. We get
\[
 \boxed{E\xrightarrow{A} E_1'\xrightarrow{A} E_2'\xrightarrow{A} E,\qquad P\mapsto P\text{ after three steps}.}
\]
The same map can permute base points nontrivially while the three-step composite is the identity. Any closed chain of origin-preserving isomorphisms acts by a sign. A sign whose cube is one is the identity.

**Why these are the only rational partners.** In a Jordan basis the invertible matrices commuting with Frobenius on \(E[3]\) are precisely \(\pm I,\pm U,\pm U^2\). Each rational origin-preserving isomorphism of a member to \(E\) is induced by a projectivity since a line cuts out the divisor class \(3O\). The action on the four frame points determines that projectivity. The two signs give the same source member. There are thus at most three rational members isomorphic to \(E\), including \(E\) itself. A member with that same \(j\) cannot be its nontrivial quadratic twist, since the twist has trace \(-t\) while shared 3-torsion forces trace \(t\bmod3\). There are exactly three.

## 3. Which members appear on the K3 surface?

The slope family from the K3 calculation has parameter \(\lambda=-m^2\) by the quartic invariant identities in [PrimeK3Hesse.lean](PrimeK3Hesse.lean). Write \(a_\lambda,b_\lambda\) for the coefficients of the short Weierstrass model in that file. Equality of the two \(j\)-invariants is equivalent on the smooth locus to
\[
 f(\lambda)=b^2 a_\lambda^3+27 b_\lambda^2=0 .
\]
The [independent finite-field calculation](check_hesse_parameters.py) verifies the following using only polynomial arithmetic over \(k\).

| Check | Exact result |
|---|---|
| Degree of \(f\) | 11 |
| Common roots with the discriminant | None |
| Degree of \(\gcd(f(T),T^p-T)\) | 2 |
| Product of the two finite rational roots | Nonsquare |
| Degree of \(\gcd(f(-M^2),M^p-M)\) | 2 |

Lean checks two distinct smooth parameter witnesses and the square classes of their negatives. Precisely one finite member lifts to rational slopes, with two choices of opposite sign. The other needs a quadratic extension of the slope field. Thus there are three rational slope values giving the same \(j\), but only **two distinct Hesse parameters** among them, including infinity. The three-cycle on distinct cubics cannot be followed entirely in the rational slope family.

Even over the algebraic closure the parameter three-cycle has no lift to an automorphism of this quadratic slope cover. Such a lift would preserve the branch pair \(\{0,\infty\}\). An order-three permutation of that pair would have to fix infinity, whereas \(A\) moves it. This concerns this particular cover.

## 4. Isogenies and the full rational point group

An order-three algebraic endomorphism must be invertible since its square supplies an inverse. This already rules out an order-three return from arbitrary algebraic paths. More explicitly, any chain of isogenies ending on \(E\) belongs to its endomorphism ring. For P-256, the [ordinary Frobenius field](https://math.mit.edu/classes/18.783/2021/LectureNotes13.pdf#page=3) is quadratic and does not contain a primitive cube root. The nonsquare test of [PrimeJacobianCM.lean](PrimeJacobianCM.lean) checks this even with rational denominators.

For chains of degree-three isogenies there is a stronger restriction. The [CM field discriminant](https://safecurves.cr.yp.to/disc.html) equals \(t^2-4p\), so the endomorphism ring is \(\mathbb Z[\pi]\). A loop of \(d\) degree-three isogenies has degree
\[
 N(u,v)=u^2+tuv+pv^2=3^d.
\]
As \(p\equiv4\) and \(t\equiv7\pmod9\), divisibility by nine forces both coefficients to be divisible by three. Repeated division and exclusion of norm three show that \(d\) is even and the return is exactly \([\pm3^{d/2}]\). The length-two case recovers the signed tripling seen on the K3 surface. This concerns geometric degree and does not assert that every such scalar has the same order after reduction on a finite group.

For a path of group homomorphisms on rational points defined over the base field, every intermediate elliptic group in a nonzero return must have order divisible by \(n\). The [Hasse interval](https://math.mit.edu/classes/18.783/2015/LectureNotes8.pdf#page=1) contains only one such multiple, namely \(n\). Thus all intermediate groups have order \(n\) and the maps between them are bijections. The horizontal Hessian companion has even order because \((0,0)\) has order two. A return through its rational point group must vanish. An additive return factoring entirely through nine states also vanishes, even allowing arbitrary encoding and decoding.

The abstract cyclic group of order \(n\equiv1\pmod3\) still has two order-three scalar automorphisms. Choosing either requires information beyond the shared flexes. The argument only constrains the constructions described here.

## 5. The local lift and its limit across fibers

There is a real distinction between one chosen fiber and the family.

**On P-256 alone.** Set \(D=4p-t^2\). Since \(D/3\equiv1\pmod3\), Hensel's lemma gives a unit \(s\in\mathbb Z_3\) with \(s^2=D/3\) and \(s\equiv1\pmod3\). In the commutative algebra generated by Frobenius on the 3-adic Tate module,
\[
 u=\frac{2\pi-t-s}{2s},\qquad u^2+u+1=0,\qquad u\equiv\pi-1\pmod3 .
\]
Thus \(u\) and its inverse give compatible order-three actions on the tower of 3-power torsion groups. This does not contradict the absence of such an element in the rational endomorphism field. The unit \(n\in\mathbb Z_3^\times\) rules out a unital reduction from \(\mathbb Z_3\) to \(\mathbb Z/n\mathbb Z\). No nonzero module over \(\mathbb Z_3\) can be killed by \(n\).

**Across the pencil.** A uniform endomorphism of the 9-torsion over the identity of the smooth parameter space must commute with geometric monodromy, the permutations induced by continuing torsion points around the family. The common nonscalar action fails this test already at level nine. Here is a function-field proof.

Over an algebraic closure of the constants use the [Hesse normal form](https://arxiv.org/pdf/math/0611590#page=4)
\[
 X^3+Y^3+Z^3=3zXYZ
\]
with base field \(K=\bar k(z)\), origin \(O=(1:-1:0)\) and primitive cube root \(\zeta\). The flexes are constant. For a flex \(T\), the ratio \(f=L_T/L_O\) of tangent forms has divisor \(3(T-O)\). Pullback by \([3]\) kills the class of \(T-O\) in \(\operatorname{Pic}^0\) since the dual of \([3]\) is \([3]\). Thus \(f\circ[3]=c g^3\) for \(c\in K^\times\), \(g\in K(E)\). The principal function can be normalized at the rational origin. Evaluating at lifts of any two flexes away from the zero and pole shows that the ratio of their values is a cube in \(K(E[9])\).

* Take \(T=(1:0:-1)\) and \(f=(X+zY+Z)/(X+Y+zZ)\). Compare \((1:-\zeta^j:0)\), for \(j=1,2\), with \((0:1:-1)\). This supplies cube roots of \(1-\zeta z\) and \(1-\zeta^2 z\), up to constant cubes.
* Take \(T'=(1:-\zeta:0)\) and \(f'=(X+\zeta^2Y+\zeta zZ)/(X+Y+zZ)\). Compare \((1:0:-1)\) with \((1:-\zeta^2:0)\). This supplies a cube root of \((1-\zeta z)/(1-z)\), hence also of \(1-z\).

The three linear factors have distinct simple zeros. No product with exponents in \(\{0,1,2\}\), other than the trivial one, is a cube in \(K\). The three radical extensions together therefore have degree 27. Indeed a proper subgroup of \(\mu_3^3\) would fix a nontrivial monomial in the radicals, contradicting these valuations.

All flexes and ninth roots of unity are rational over \(K\). By [Galois equivariance of the Weil pairing](https://math.mit.edu/classes/18.783/2021/LectureNotes23.pdf#page=13), the geometric image on 9-torsion lies in
\[
 \ker(\operatorname{SL}_2(\mathbb Z/9)\to\operatorname{SL}_2(\mathbb F_3))
 =I+3\mathfrak{sl}_2(\mathbb F_3).
\]
This kernel has order 27. The radical calculation proves equality. The degree-two slope change preserves this image because its degree is coprime to 27. Commuting with both \(I+3E_{12}\) and \(I+3E_{21}\) forces a matrix to be scalar modulo three. Thus neither nonscalar shared order-three action extends as a single base-preserving 9-torsion endomorphism of the family. This does not exclude the parameter-moving projectivity of §2.

## 6. Verification

The package includes the local sources, the Lean and Mathlib v4.29.1 pins, a build log, checksums and a standard-library Python cross-check. In the unpacked project run

~~~sh
lake exe cache get
lake build
python3 -B check_hesse_parameters.py
~~~

| Lean module | Checked result |
|---|---|
| [PrimeHesseCycle](PrimeHesseCycle.lean) | Frobenius residues, signed cubic action and the six-element centralizer in a Jordan basis |
| [PrimeHesseOrbit](PrimeHesseOrbit.lean) | Three-member orbit and trivial cubic return under projective-action hypotheses, plus the two extensions with identical flex data |
| [PrimeHesseParameters](PrimeHesseParameters.lean) | Two exact parameter witnesses, discriminants, same-j equations and square classes |
| [PrimeHesseLoops](PrimeHesseLoops.lean) | Exhaustion under the projective extension hypothesis, obstruction in the Frobenius field and independence of finite-level restrictions |
| [PrimeHesseFinite](PrimeHesseFinite.lean) | Additive round trips through rational groups, including the companion and the nine-state case |
| [PrimeHesseNorm](PrimeHesseNorm.lean) | Classification of all norms that are powers of three |
| [PrimeHesseLocal](PrimeHesseLocal.lean) | Hensel lift and lack of reduction to the rational group order |
| [PrimeHesseNine](PrimeHesseNine.lean) | Scalar reduction for operators commuting with the indicated level-nine transports |

The geometric identification of flexes, faithful projective extension, Tate-module action, endomorphism ring, Hasse bound and the monodromy calculation are external mathematical inputs. The Lean files check the stated deductions with explicit hypotheses. In particular, the existence of the plane projectivity uses the cited geometric theorem. The independent polynomial check establishes the rational parameter count directly by computing the two gcds. No full algebraic-geometric construction of the pencil in Lean is claimed.
