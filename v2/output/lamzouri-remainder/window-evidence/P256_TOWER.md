# What the conjugates of the P-256 cubic action record

**Each operator has nine lifts. Frobenius fixes three lifts of the distinguished operator, and only one of the three has fixed children of its own.** This selects a unique infinite Frobenius-compatible branch for each of the two orientations. It gives a symmetry of the 3-adic Tate module. A return to the original algebraic curve still cannot have exact order three.

The distinction is between geometric monodromy as the Hesse parameter varies and the action of arithmetic Frobenius at one chosen fiber. Both act on the same set of marked matrices. The groups acting on them are different.

## 1. The first nine children

Write \(E/\mathbb F_p\) for [P-256](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21), \(n=\#E(\mathbb F_p)\), \(t=p+1-n\) and \(\pi\) for Frobenius. Set \(R_r=\mathbb Z/3^r\mathbb Z\) for \(r\ge1\). Use the orientation \(U=-\pi|_{E[3]}\). In a basis chosen below,
\[
 U=\begin{pmatrix}1&-1\\0&1\end{pmatrix}\pmod3,\qquad
 C=\begin{pmatrix}1&-1\\3&-2\end{pmatrix},\qquad C^2+C+I=0 .
\]
At level 9 the nine conjugates are precisely
\[
 C+3X(a,b),\qquad X(a,b)=
 \begin{pmatrix}a&b\\0&-a\end{pmatrix},\qquad a,b\in\mathbb F_3 .
\]
The same formula with \(3^r\) replacing \(3\) describes the nine lifts of \(C\bmod 3^r\) at every step. Trace fixes the second diagonal digit. Expanding the determinant modulo \(3^{r+1}\) forces the lower-left digit to vanish. Since \(\pi\equiv-U\pmod3\) and \(\pi C=C\pi\), conjugation by Frobenius acts on the two remaining digits by
\[
 \boxed{(a,b)\longmapsto(a,b+2a)\pmod3.}
\]

| First digit \(a\) | Frobenius on the three values of \(b\) | Does a fixed child continue? |
|---|---|---|
| 0 | \(0,1,2\) each fixed | Only \(b=0\) |
| 1 | \(0\to2\to1\to0\) | None fixed |
| 2 | \(0\to1\to2\to0\) | None fixed |

For instance the three fixed matrices at level 9 have top-right entries \(8,2,5\) and the same other entries. Of these, only the one with top-right entry 8 has a fixed lift to level 27. All nine matrices have ordinary lifts. The extra requirement is commutation with Frobenius.

The line fixed by \(U\) in \(\mathbb F_3^2\) has a different fate. No matrix in this orbit preserves a free rank-one summand modulo 9. On such a summand it would act by a scalar \(x\) with \(x^2+x+1=0\pmod9\). The only possible residue modulo 3 is 1, and substituting \(1+3z\) gives 3 modulo 9.

## 2. A two-parameter family at every level

Let \(\Gamma_r\) be the kernel of reduction from \(\operatorname{SL}_2(R_r)\) to \(\operatorname{SL}_2(\mathbb F_3)\). Keep a single torsion basis fixed while taking all conjugates \(GCG^{-1}\) with \(G\in\Gamma_r\). These operators have the same trace, determinant and reduction. Conversely, these conditions describe exactly the orbit. Its elements are
\[
 M(A,B)=\begin{pmatrix}
 A&B\\
 -(A^2+A+1)/B&-1-A
 \end{pmatrix},
 \qquad A\equiv1,\quad B\equiv-1\pmod3 .
\]
Here \(B\) is a unit. The formula follows by solving the trace and determinant equations. To see transitivity, conjugate by
\[
 G(s,z)=\begin{pmatrix}s&0\\z&s^{-1}\end{pmatrix},
 \quad s\equiv1,\ z\equiv0\pmod3 .
\]
The new first row is \((1+sz,-s^2)\). Squaring permutes the elements of \(1+3R_r\) since the sum of any two of them is a unit. Thus \(s\) and then \(z\) are uniquely determined. These triangular matrices act simply transitively. Choosing \(C\) as origin identifies the set with this group. The two digits per level are coordinates, and the group operation includes the conjugation \(z\mapsto s^{-2}z\) of the lower unipotent subgroup by the diagonal subgroup.

Consequently the orbit has \(9^{r-1}\) elements, each with nine children under reduction. The inverse limit is parametrized by \((1+3\mathbb Z_3)\times(-1+3\mathbb Z_3)\). The trace-zero matrix \(2M+I\) squares to \(-3I\). Equivalently the points record different embeddings of the ramified quadratic ring \(\mathbb Z_3[X]/(X^2+X+1)\) into the endomorphisms of a marked rank-two lattice. Injectivity follows from the unit off-diagonal entry of \(M\). Under a change of basis they are conjugate. With the basis held fixed they are distinct actions.

This count is for cyclotomic lifts of the chosen orientation. Every compatible nonidentity action of cube one on a rank-two 3-adic lattice is cyclotomic. Over \(\mathbb Q_3\), \(X^2+X+1\) is irreducible since its discriminant \(-3\) has odd valuation. The minimal polynomial divides \(X^3-1\) and has degree at most two. Also a cubic action congruent to the identity must be the identity, as shown directly in [PrimeTowerTate](PrimeTowerTate.lean). Isolated solutions of \(M^3=I\) at a finite level need not all satisfy the cyclotomic equation.

## 3. Why P-256 selects a unique compatible branch

Set \(D=4p-t^2\). We have \(D/3\equiv1\pmod3\). Choose the unique square root \(s\equiv1\pmod3\) of \(D/3\) in \(\mathbb Z_3\). By the Frobenius equation, on \(T_3E=\varprojlim E[3^r]\),
\[
 C_0=\frac{t-s-2\pi}{2s},\qquad C_0^2+C_0+I=0,\qquad
 \pi=\frac{t-s}{2}I-sC_0 .
\]
The orientation of \(C_0\) reduces to \(U\). Its inverse is the lift from [the earlier calculation, §5](P256_HESSE.md). The reduction is nonscalar since \(\det(\pi+I)=p+1+t\equiv3\pmod9\), while \(\pi\bmod3\) has repeated eigenvalue \(-1\). Both \(C_0\) and \(C\) have cyclic vectors modulo three and hence over \(\mathbb Z_3\). In the basis consisting of such a vector and its image, each has the same companion matrix. This gives the asserted basis with \(C_0=C\).

As \(s\) is a unit, commuting with \(\pi\) is equivalent to commuting with \(C\). A matrix commuting with \(C\) is \(xI+yC\) by cyclicity. Requiring trace \(-1\), determinant 1 and reduction \(U\) gives
\[
 2x=y-1,\qquad 3(y-1)(y+1)=0,\qquad y\equiv1\pmod3 .
\]
Since \(y+1\) is a unit, \(d=y-1\) satisfies \(3d=0\). For \(r\ge2\) the full fixed set is
\[
 M_d=\begin{pmatrix}1&-1-d\\3&-2\end{pmatrix},
 \qquad d=0,\ 3^{r-1},\ 2\cdot3^{r-1}\ \text{in }R_r .
\]
Every one reduces to \(C\) at the preceding level. Thus any compatible fixed sequence equals \(C\) at every level. Inversion gives the other orientation. This proves the assertion about children in §1 and explains why counting three fixed candidates separately at every finite level overcounts the infinite branches.

## 4. When longer Frobenius cycles first appear

For P-256 one obtains
\[
 t=89188191154553853111372247798585809583,\qquad v_3(t^2-p)=3.
\]
Write \(\pi^{3^k}=a_k+b_k\pi\) with \(a_0=0,b_0=1\). Cubing and using \(\pi^2=t\pi-p\) gives
\[
 a_{k+1}=a_k^3-3pa_k b_k^2-pt b_k^3,\quad
 b_{k+1}=b_k\left(3a_k^2+3ta_k b_k+(t^2-p)b_k^2\right).
\]
At \(k=1\) the coefficient \(a_1=-pt\) is a unit and \(v_3(b_1)=3\). Each subsequent cubing preserves the unit and increases the valuation of \(b_k\) by one. Thus \(v_3(b_k)=k+2\) for \(k\ge1\).

Let \(F\) act by conjugation by \(\pi\). The commutator with \(\pi^{3^k}\) is \(b_k\) times the commutator with \(\pi\). For \(k\ge1\) all matrices are fixed by \(F^{3^k}\) when \(r\le k+3\), since every matrix already commutes modulo three. Otherwise a matrix must reduce to a fixed one at exponent \(r-k-2\ge2\). The three choices at that exponent each have \(9^{k+2}\) lifts. Hence
\[
 \#\operatorname{Fix}_r(F^{3^k})=
 \begin{cases}
  9^{r-1}&r\le k+3,\\
  3\cdot9^{k+2}&r>k+3
 \end{cases}
 \quad(k\ge1).
\]
Subtract consecutive fixed counts and divide by the new cycle length. The resulting cycle counts agree with [exhaustive enumeration](check_tower_conjugates.py).

| Torsion | Operators | Fixed | 3-cycles | 9-cycles | 27-cycles |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 0 | 0 | 0 |
| 9 | 9 | 3 | 2 | 0 | 0 |
| 27 | 81 | 3 | 26 | 0 | 0 |
| 81 | 729 | 3 | 242 | 0 | 0 |
| 243 | 6,561 | 3 | 728 | 486 | 0 |
| 729 | 59,049 | 3 | 728 | 1,944 | 1,458 |

The cycle lengths are extension degrees needed for the corresponding torsion operators to commute with powers of Frobenius. They say nothing by themselves about the order of a rational point.

## 5. What happens when fibers change

In the [Hesse pencil](https://arxiv.org/pdf/math/0611590#page=4) the nine flexes coincide. There is no corresponding equality of the full 9-torsion sets of distinct members. The ordinary transition \(Q\mapsto[3]Q\) preserves the parameter. To change a fiber at each step one needs maps comparing the fibers.

**A working construction.** Use the projectivity \(A\) from [the earlier calculation, §2](P256_HESSE.md), obtained by [Anema, Top and Tuijp, Proposition 7.1](https://www.math.rug.nl/~top/HessePencil.pdf#page=6). It permutes three smooth cubics and satisfies \(A^3=1\). At level \(r\) take the points \(A^r E[3^r]\) with transition \(A^{-1}[3]\). Then \(A^{-r}\) identifies this tower with the ordinary one. More generally, changing frames by any \(C_r\) and transporting the transition to \(C_r[3]C_{r+1}^{-1}\) gives an isomorphic inverse limit. The three-step return for this particular \(A\) is the identity.

**A return that descends to the family.** Each natural map along a path satisfies \(M_i\rho_i(\gamma)=\rho_{i+1}(\gamma)M_i\) for the transported loop actions. Composition cancels the intermediate actions. Once the return covers the identity on the original base, it commutes with the original monodromy. This argument needs no invertibility of the intermediate maps. Over the full smooth pencil at level nine, commutation with the two elementary transports forces scalar reduction. A path ending over another parameter, an arbitrary identification at one point, or a path on a new cover without descent has no such automatic commutation requirement.

**How much base change suffices.** Over algebraically closed constants, the tangent-function calculation in [the earlier calculation, §5](P256_HESSE.md) gives the entire group \(\Gamma_2=I+3\mathfrak{sl}_2(\mathbb F_3)\). The [Weil pairing](https://math.mit.edu/classes/18.783/2021/LectureNotes23.pdf#page=13) bounds the higher image by \(\Gamma_r\). To prove equality, lift each level-nine element and use
\[
 (I+3X+9Y)^{3^{j-1}}\equiv I+3^jX\pmod {3^{j+1}}\qquad(j\ge1).
\]
This supplies every trace-zero direction in the next kernel. The determinant-one condition allows only those directions. Induction gives equality at all levels. The quadratic slope change in the K3 calculation preserves the image because these groups have 3-power order.

The stabilizer of a specified operator in §2 has index \(9^{r-1}\). By the [finite étale cover correspondence](https://stacks.math.columbia.edu/tag/0BND), this is the exact minimum degree of a connected geometric cover of the smooth base on which that marked operator becomes single-valued. Any such cover has degree divisible by that index. The stabilizers for the compatible \(C\) are nested, so one can take a tower of covers with successive degrees nine. No single finite cover works for all levels. This concerns one marked return over the identity, with no requirement that the covers be Galois. Merely transporting the entire conjugacy class requires no choice of representative.

## 6. What the infinite branch gives on P-256

* **On the Tate module**, the two orientations really do yield nontrivial order-three operators. The inverse limit in §3 is one of them.
* **On the algebraic curve**, the cube of an endomorphism being the identity makes it an origin-preserving automorphism. For P-256, \(a=-3\) and \(b\ne0\) in characteristic greater than three imply \(j\ne0,1728\). The [automorphism classification](https://math.mit.edu/classes/18.786/2024/LectureNotes21.pdf#page=2) leaves only the two signs. Neither has exact order three.
* **For variable algebraic approximations**, let \(f_r\) induce a matrix from the marked orbit on \(E[3^r]\). Its determinant is 1 modulo \(3^r\). By the determinant–degree formula ([Silverman, The Arithmetic of Elliptic Curves, III.8.6](https://doi.org/10.1007/978-0-387-09494-6)), \(d_r=\deg f_r\equiv1\pmod{3^r}\). Degree one is excluded by the nonscalar flex action. Therefore \(d_r\ge3^r+1\), irrespective of how the intervening curves are chosen. This particular bound requires no determination of the full endomorphism ring. It is a degree bound, not a running-time estimate.
* **On the rational group**, the prime order \(n\equiv1\pmod3\) permits two order-three scalar automorphisms. The 3-adic action selects neither. To see this even for an entire sequence, first approximate \(C_0\) by integer combinations of \(I,\pi\) modulo \(3^r\). Fix any algebraic map \(g\) on \(E\). Combine the approximants with \(g\) by the Chinese remainder theorem for \(3^r\) and \(n\). This preserves all current and earlier 3-power restrictions but prescribes \(g\) on \(E[n]\) at every step. Taking \(g=0\) and \(g=I\) gives identical 3-adic limits with different constant rational actions.

## 7. Verification and scope

In the standalone project, run the following with Lean and Mathlib v4.29.1.

~~~sh
lake exe cache get
lake build
python3 -B check_tower_conjugates.py
python3 -B check_hesse_parameters.py
~~~

| Lean source | Checked content |
|---|---|
| [PrimeTowerOrbit](PrimeTowerOrbit.lean) | Two coordinate bijections, exact orbit size, orbit classification and the degree bound from a determinant hypothesis |
| [PrimeTowerCentral](PrimeTowerCentral.lean) | Centralizer equations and the exact form of the commuting lifts |
| [PrimeTowerFixed](PrimeTowerFixed.lean) | Three candidates, unique continuing branch, affine Frobenius commutant, digit shear and scalar obstruction modulo 9 |
| [PrimeTowerFrobenius](PrimeTowerFrobenius.lean) | Frobenius coefficient recurrence, commutator identity and exact valuations |
| [PrimeTowerTate](PrimeTowerTate.lean) | A nonidentity cubic operator on a finite-rank 3-adic lattice is visible modulo three |
| [PrimeTowerPaths](PrimeTowerPaths.lean) | Intertwining along arbitrary finite paths and descent at level nine |
| [PrimeTowerLimit](PrimeTowerLimit.lean) | Constant base under ordinary transitions, transported inverse limits and simultaneous sequences with prescribed rational action |
| [PrimeTowerCube](PrimeTowerCube.lean) | Iterated congruence calculation used to lift the monodromy image |
| [PrimeTowerDegree](PrimeTowerDegree.lean) | Independent degree calculation in the integral Frobenius order and unboundedness |

The code uses index \(r\) for modulus \(3^{r+1}\) in the orbit, centralizer and fixed-branch files. The displayed mathematics uses exponent \(r\) for modulus \(3^r\). The finite-field script compares actual conjugates with the first-row parametrization and enumerates the Frobenius permutations through exponent six. The general cycle counts are derived above from the checked valuation and branching statements. The geometric identifications, monodromy argument, covering interpretation and application of the determinant–degree theorem are mathematical arguments outside Lean. The archive contains the local Lean sources, dependency pins, the earlier Hesse note, Python checks, build log and checksums.

