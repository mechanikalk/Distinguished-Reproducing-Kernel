# The full P-256 conjugacy family under Frobenius

**Frobenius preserves one scalar and rotates a second coordinate by a fixed multiplier.** This describes all eight possible nonidentity reductions modulo three. In the previously studied orientation, each nonzero norm gives exactly **18 orbit closures**. Six further reductions form a second case with **9 closures** for each admissible scalar. Only the two central operators are fixed at infinite precision.

All operators here act on the geometric 3-power torsion of [P-256, NIST SP 800-186 §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21). The point group over the prime field has a different order \(n\). We keep a basis fixed when comparing operators. The group acting is specified at each step.

## 1. An example that separates two orbits

Use \(\delta^2=-3\) and the coordinate \(w\) of §3. Consider
\[
 w_1=1,\qquad w_2=\frac{1+9\delta}{1-9\delta}.
\]
Both have quadratic norm 1. They coincide modulo 9, so their conjugates agree on all 27-torsion. At the next level their coordinates reduce modulo 27 to \(1\) and \(1+18\delta\). The first Frobenius cycle modulo 27 is
\[
 1\ \longrightarrow\ 13+4\delta\ \longrightarrow\ 13+23\delta\
 \longrightarrow\ 1.
\]
The second coordinate lies outside this cycle. **Their actions first separate on 81-torsion and no higher lift can reconnect their Frobenius orbits.** This explains why a scalar invariant and the number of conjugates do not describe the dynamics.

## 2. Coordinates for all eight reductions

Let \(p,n\) be the field characteristic and the prime group order, \(t=p+1-n\), and \(s\in\mathbb Z_3\) the root of \(s^2=(4p-t^2)/3\) with \(s\equiv1\pmod3\). The [previous analysis](P256_TOWER.md) establishes a cyclic basis for the local cubic action. We use the equivalent integral basis \(1,\delta\) of \(\mathcal O=\mathbb Z_3[\delta]\). Indeed \(2\) is a unit, so \(1,\omega\) with \(\omega=(\delta-1)/2\) is another integral basis. The polynomial \(X^2+3\) is Eisenstein, so \(\delta\) is a uniformizer. See [Sutherland on totally ramified extensions](https://math.mit.edu/classes/18.785/2021fa/LectureNotes11.pdf).

Let a bar send \(\delta\) to \(-\delta\), write \(N(z)=z\bar z\), and normalize \(v_\delta(\delta)=1\). Frobenius acts by multiplication by
\[
 \pi=(t-s\delta)/2,\qquad \lambda=\pi/\bar\pi,\qquad
 N(\lambda)=1,\qquad \lambda\equiv13+4\delta\pmod{27}.
\]
For an operator \(M\) with nonidentity cubic reduction and \(M^2+M+I=0\), put
\[
 J=2M+I=\begin{pmatrix}a&b\\c&-a\end{pmatrix},\qquad a^2+bc=-3 .
\]
These are precisely the matrices in the full \(\mathrm{GL}_2\) conjugacy class of multiplication by \(\omega\), after converting back by \(M=(J-I)/2\). A cyclic vector modulo three gives a basis with its image over every local ring in the tower. All have the same companion matrix. Conversely conjugation preserves these identities. This concerns the compatible cyclotomic family, excluding isolated solutions of \(M^3=I\) which fail to lift.

Define
\[
 H=3c-b,\qquad Z=3c+b-2a\delta.
\]
Direct multiplication gives the two key formulas
\[
 \boxed{N(Z)=H^2-36,\qquad F:(H,Z)\longmapsto(H,\lambda Z)}
\]
where \(F(M)=\pi M\pi^{-1}\). Equivalently \(H=-\operatorname{tr}(DJ)\), with \(D\) multiplication by \(\delta\). For \(Z=u+v\delta\) the inverse at infinite precision is
\[
 a=-v/2,\quad b=(u-H)/2,\quad c=(u+H)/6.
\]
Thus \(u\equiv-H\pmod3\) is required. At finite precision dividing by 6 would lose information. We treat the two cases separately.

| Reduction of \(J\) modulo 3 | Number | Frobenius | Coordinates for finite comparisons |
|---|---:|---|---|
| \(b=0,\ a=0,\ c=\pm1\) | 2 | Each preserved | One \(w\) chart per orientation |
| \(b=\pm1,\ a\) arbitrary, \(c=-a^2/b\) | 6 | Two triples | \(H,Z\) with \(H\) a unit |

The earlier geometric monodromy group fixes the reduction modulo three. Each of these eight pieces is one orbit under that group. Passing to the full linear group changes the marking on the flexes. It does not mean a path in the Hesse base realizes every marking.

## 3. A linear coordinate on the original family

Let \(C\) denote multiplication by \(\omega\), and \(S\) conjugation in \(\mathcal O\). For \(w=A+B\delta\), set
\[
 G_w=1+\delta w S=
 \begin{pmatrix}1-3B&3A\\ A&1+3B\end{pmatrix},\quad
 d_w=\det G_w=1-3N(w),\quad C_w=G_w C G_w^{-1}.
\]
The determinant is a unit. As \(S\pi=\bar\pi S\), we obtain the exact law
\[
 \boxed{F(C_w)=C_{\lambda w}.}
\]
The inverse orientation consists of \(C_w^{-1}\), with the same dynamics.

In the formulas below \(P(z)\) means multiplication by \(z\). The relative matrix identity
\[
 \operatorname{adj}(G_v)(C_w-C_v)G_w=3P(w-v)S
\]
shows that \(C_w=C_v\) modulo \(3^r\) exactly when \(w=v\) modulo \(3^{r-1}\). All these conjugates agree modulo three. The chart accounts for \(9^{r-1}\) distinct matrices, the full size of the orbit with this reduction. This proves surjectivity without assuming \(G_w\) itself is congruent to the identity. The Lean proof uses \(D=2C+I\) and transposes the matrices when invoking the earlier count to put the unit entry in the upper right.

Taking determinants gives an intrinsic comparison of two operators,
\[
 \det(C_w-C_v)=\frac{-9\,N(w-v)}{d_w d_v}.
\]
In particular \(v_3(\det(C_w-C_v))=2+v_\delta(w-v)\) for distinct \(w,v\). The action preserves this distance. At the center,
\[
 H(C_w)=6\frac{1+3N(w)}{1-3N(w)} ,
\]
where \(H\) is evaluated using \(J=2C_w+I\). The inverse orientation negates \(H\). Within either orientation the scalar and the norm determine each other at infinite precision. At finite precision the determinant can lose digits.

## 4. The eighteen labels and the infinite limit

Let \(T=\{\alpha\in\mathcal O^\times:N(\alpha)=1\}\). Modulo 27 the 54 norm-one residues have unique expressions
\[
 (5+\delta)^i(13+4\delta)^j,\qquad 0\le i<18,\quad 0\le j<3 .
\]
Here \(5+\delta\) is used **only modulo 27**. Frobenius advances \(j\) by one and fixes \(i\). The finite enumeration and uniqueness are checked by the Lean kernel.

Why can finer precision never split one of these labels? Write \(\pi^{3^k}=a_k+b_k\pi\). For P-256 the recurrence in [PrimeTowerFrobenius](PrimeTowerFrobenius.lean) gives \(b_0=1\) and \(v_3(b_k)=k+2\) for \(k\ge1\), starting with \(v_3(t^2-p)=3\). Since \(\pi-\bar\pi=-s\delta\),
\[
 v_\delta(\lambda^{3^k}-1)=
 \begin{cases}1&k=0,\\2k+5&k\ge1.\end{cases}
\]
Consequently the order of \(\lambda\) modulo \(3^{m+3}\) is \(3^{m+1}\). The order of \(\lambda^3\) there is \(3^m\). A norm-one element \(u+v\delta\) reducing to 1 modulo 27 has only \(3^m\) possibilities for \(v\). Once \(v\) is fixed, \(u^2=1-3v^2\) determines \(u\) uniquely on the branch \(u\equiv1\pmod3\). Therefore \(\lambda^3\) generates the entire kernel of reduction on this group. Each of the 54 residues lifts to genuine phases by lifting its unit real coordinate with Hensel's lemma.

For \(w\ne0\), put \(j=v_\delta(w)\), \(u=w/\delta^j\), and take the unique \(q\equiv1\pmod3\) with \(q^2=N(u)\). The phase \(\alpha=u/q\) belongs to \(T\). The **complete orbit-closure invariants** are \(N(w)\) and the label \(i\) of \(\alpha\bmod27\). Equivalently, for equal nonzero norms,
\[
 w'\in\overline{\{\lambda^n w:n\ge0\}}
 \quad\Longleftrightarrow\quad
 w'/w\bmod27\ \in\ \{1,13+4\delta,13+23\delta\}.
\]
The norm fixes \(j\) and \(q\). To prove the reverse implication, use the finite kernel argument at each precision. Every neighborhood of \(w'\) is hit by some iterate. A single integer \(n\) working at all precisions would be the stronger statement \(w'=\lambda^n w\).

Every nonzero norm that occurs in the chart therefore has 18 orbit closures, each with a dense forward orbit and no periodic points. On each closure \(F\) is conjugate to addition by one on \(\mathbb Z_3\). Indeed at precision \(3^{m+3}\) positions are indexed by exponents modulo \(3^{m+1}\), with ordinary reduction as transition. The center \(w=0\) is fixed.

## 5. Exact finite periods and how every cycle lifts

In either original orientation, work modulo \(\delta^{2(r-1)}\) in \(w\). For a nonzero class let \(j=v_\delta(w)\) and \(h=2(r-1)-j\), the number of remaining \(\delta\)-digits. The return condition is \(\lambda^n\equiv1\pmod{\delta^h}\). The valuation formula of §4 gives
\[
 \operatorname{period}(h)=
 \begin{cases}
 1&h=1,\\
 3&2\le h\le7,\\
 3^{\lfloor h/2\rfloor-2}&h\ge8 .
 \end{cases}
\]
A power of three returns, so the minimal period must divide it. This justifies testing only powers of three. For the full cycle label at finite level, retain \(j\), the norm of \(u=w/\delta^j\) modulo \(3^{\lceil h/2\rceil}\), and the class of \(u\) under \(1,\lambda,\lambda^2\) modulo \(\delta^{\min(h,6)}\). Using just the norm of \(w\) reduced at the displayed level can discard information when \(j>1\).

To justify the count, write a unit modulo \(\delta^h\) as \(a+b\delta\). The real coordinate has \(\lceil h/2\rceil\) ternary digits and the other has \(\lfloor h/2\rfloor\). For fixed allowed unit norm and each \(b\), there are exactly two choices of \(a\), by lifting the two simple roots modulo three. The resulting norm fiber has \(2\cdot3^{\lfloor h/2\rfloor}\) elements. Dividing by the period gives 2 labels for \(h\le3\), 6 for \(h=4,5\), and 18 for \(h\ge6\). For the last range reduction to six digits is onto the corresponding norm fiber there, by the same root lifting. It is onto the 18 cycles and hence one-to-one on cycles. For \(h<6\) the angular comparison uses the entire unit residue.

On increasing \(r\) by one, a nonzero parent keeps its valuation and \(h\) increases by two. A cycle has nine times as many points above it. Consequently:

| Parent | Cycles lying above it |
|---|---|
| Center \(w=0\) | Three fixed points and two triples, with only the center continuing as fixed indefinitely |
| \(h=1\) or \(h\ge6\) | Three cycles of triple length |
| \(2\le h\le5\) | Nine cycles of unchanged length |

## 6. The other six reductions

Here \(H\) is a unit. For any prescribed unit \(H\), pick \(a\) freely. The equation \(N(Z)=H^2-36\) has a unique real coordinate \(u\equiv-H\pmod3\) for the chosen imaginary coordinate \(-2a\), since \(2u\) is a unit. The value \(b=(u-H)/2\) is a unit, so recover \(c=(-3-a^2)/b\) at full precision. This gives exactly \(3^r\) operators for each unit \(H\bmod 3^r\). Now \(Z\) itself is a unit. Each cycle has length \(3^{\max(1,r-2)}\). For \(r\ge3\) the full test for equality of finite cycles is
\[
 H'=H\pmod{3^r}\qquad\text{and}\qquad
 Z'\equiv \lambda^i Z\pmod{27}\quad\text{for some }i\in\{0,1,2\}.
\]
Indeed \(Z'/Z\) has norm 1 and the kernel argument of §4 applies. At \(r=1,2\) use the actual modulus. In the infinite tower use exact equality of \(H\) and the same angular test for closure. The condition on \(u\bmod3\) chooses one of the two signs of the norm circle. Exactly **nine** of the eighteen labels survive for a fixed unit \(H\).

| Torsion | Full family | Each of the two original branches | Six moving reductions together | Period on those six | Cycles per unit \(H\) |
|---:|---:|---:|---:|---:|---:|
| 3 | 8 | 1 | 6 | 3 | 1 |
| 9 | 72 | 9 | 54 | 3 | 3 |
| 27 | 648 | 81 | 486 | 3 | 9 |
| 81 | 5,832 | 729 | 4,374 | 9 | 9 |
| 243 | 52,488 | 6,561 | 39,366 | 27 | 9 |
| 729 | 472,392 | 59,049 | 354,294 | 81 | 9 |

Thus the full marked family has \(8\cdot9^{r-1}\) members. At 729-torsion there are \(2\cdot4{,}133+4{,}374=12{,}640\) cycles in all. At infinite precision the only periodic points across the entire family are \(C\) and \(C^{-1}\), as the multiplier has infinite order and the quadratic field has no zero divisors.

## 7. What transfers to the algebraic curve

The classification describes the action on marked torsion operators. An operator fixed by Frobenius on the Tate module is an element of the completed endomorphism algebra in this construction. An algebraic endomorphism of exact order three would have its square as inverse. P-256 has \(j\ne0,1728\), so its [origin-preserving automorphism group](https://math.mit.edu/classes/18.786/2024/LectureNotes21.pdf#page=2) consists of the two signs. The tower produces no such algebraic automorphism. The 18 labels are unrelated to a decomposition of the prime-order rational point group. Sections 5 and 6 of the [earlier report](P256_TOWER.md) explain the separate descent and coprime torsion obstructions.

## 8. Verification

The archive is pinned to Lean and Mathlib v4.29.1. It includes the local proof sources, checksums, build log, Python scripts and recorded outputs. After obtaining the pinned dependencies, run

~~~sh
lake exe cache get
lake build
python3 -B check_family_coordinates.py
python3 -B check_family_full.py
~~~

| Source | Kernel-checked result |
|---|---|
| [Linear](PrimeFamilyLinear.lean), [Chart](PrimeFamilyChart.lean), [Pair](PrimeFamilyPair.lean) | Conjugation identities, exact parameter precision, bijection, equivariance and the determinant of differences |
| [Periods](PrimeFamilyPeriods.lean) | Minimal period and lifting rules from the explicit test for returns at powers of three |
| [Angles](PrimeFamilyAngles.lean), [Kernel](PrimeFamilyKernel.lean) | The 54 unique residues in 18 cycles and the upper bound for the reduction kernel |
| [Order](PrimeFamilyOrder.lean), [Ratio](PrimeFamilyRatio.lean) | Exact multiplier order and Frobenius trace, norm and residue calculations |
| [Orbits](PrimeFamilyOrbits.lean), [P256](PrimeFamilyP256.lean) | Generation of the entire kernel, equivalence of the label and reachability at each precision, one Hensel choice for all levels |
| [Full](PrimeFamilyFull.lean) | The quadric, invariant and transformation laws, unit-coordinate recovery and the reduction criterion for angular matrices of equal unit determinant |

[The chart check](check_family_coordinates.py) compares 66,430 coordinates to the original matrix orbit over six levels. [The full check](check_family_full.py) independently enumerates 531,440 matrices across those levels and tests the two remaining orientations and the six moving reductions. These are counts summed across levels. The largest single level is the last row of the table.

The geometric identification with P-256, the interpretation of the all-precision statements as topological orbit closures, the normalization of arbitrary nonzero elements, and the global case split are justified in the text. They are not a single Lean theorem constructing the elliptic curve and the topological classification from scratch. The finite checks establish the claimed enumeration only for the six levels tested.

