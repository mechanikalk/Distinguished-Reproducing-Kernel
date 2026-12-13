# What survives scalar and projective compression?

**Frobenius-orbit compression preserves every distinct multiple on a fixed quadratic coordinate line. Projectivizing that line forgets all unit multipliers.** The two operations answer different questions. Neither result identifies the chart coordinate with the scalar of a rational P-256 point.

## 1. Which modulus?

| Object | Equivalence or modulus |
|---|---|
| Ordinary homogeneous coordinates of a P-256 point | Coordinates in \(\mathbb F_p\), with \((X:Y:Z)=(uX:uY:uZ)\) for \(u\ne0\) |
| Multiples \([k]G\) in the rational group | \(k\bmod n\), where \(n\) is the prime order of \(G\) |
| The earlier quadratic parameter \(w=a+b\delta,\ \delta^2=-3\) | Coefficients modulo \(3^r\) for the chart corresponding to \(3^{r+1}\)-torsion |
| Direction of that parameter | A primitive pair \((a,b)\) up to multiplication by a unit modulo \(3^r\) |
| Projective Frobenius orbit at sufficient precision | An angular label \(i\bmod18\) once \(r\ge4\) |

The fourth row is an additional projectivization of the quadratic coordinates. On the original projective cubic, multiplying a homogeneous representative by a common factor leaves the point unchanged. Elliptic multiplication \([k]P\) uses the addition law. See [Sutherland on projective coordinates](https://math.mit.edu/classes/18.783/2022/LectureNotes1.pdf#page=1) and [NIST SP 800-186, §3.2.1.3](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=21).

## 2. A projective invariant involving the Solinas prime

P-256 uses a [generalized Mersenne modulus](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf#page=63). With \(x=2^{32}\), it is \(p=x^8-x^7+x^6+x^3-1\). Let \(t=p+1-n\). Frobenius \(\pi\) has trace \(t\), determinant \(p\), and characteristic equation \(\pi^2-t\pi+p=0\). Multiplying a two-dimensional operator by a unit scales its trace once and its determinant twice. Consequently
\[
 \kappa=\frac{t^2}{p}
\]
is invariant under projective rescaling. Since \(p\) is a 3-adic unit the denominator poses no problem. The cube is
\[
 \pi^3=(t^2-p)\pi-ptI.
\]
The reduction of \(\pi\) is nonscalar modulo three. Indeed its repeated eigenvalue is \(-1\), and \(\det(\pi+I)=p+1+t\equiv3\pmod9\) rules out \(\pi\equiv-I\). Thus \(\pi^3\) is scalar modulo \(3^k\) exactly when \(3^k\mid t^2-p\).

The sparse formula gives \(x\equiv130\) and \(p\equiv166\pmod{243}\). Calculating the order separately yields
\[
 v_3(p-4)=4,\quad v_3(n-7)=3,\quad v_3(t+2)=3,\quad
 v_3(\kappa-1)=v_3(t^2-p)=3.
\]
The mechanism can be seen by expanding
\[
 t^2-p=4(n-7)-5(p-4)+((p-4)-(n-7))^2.
\]
Since \(p\equiv4\pmod{81}\) and \(n\equiv7\pmod9\), the right side reduces to \(4(n-7)\equiv54\pmod{81}\). **The projective cube is the identity modulo 27 and ceases to be the identity modulo 81.** The field residue cancels out of this last congruence, leaving the group order to decide it.

## 3. Projective cycles at fixed field modulus

For each trace \(T\) below, choose \(s\equiv1\pmod3\) with \(s^2=(4p-T^2)/3\). Write \(\pi=(T-s\delta)/2\), with conjugation changing the sign of \(\delta\), and let \(\lambda=\pi/\bar\pi\). In the quadratic chart the Frobenius action is \(w\mapsto\lambda w\). We have \(N(\lambda)=1\) and \(\lambda\equiv1\pmod\delta\).

Let \(e=v_3(T^2-p)\). If \(\pi^{3^k}=a_k+b_k\pi\), then \(b_1=T^2-p\), \(a_1=-pT\), and
\[
 b_{k+1}=b_k(3a_k^2+3Ta_k b_k+(T^2-p)b_k^2).
\]
For these traces \(a_k\) stays a unit and \(3\mid b_k\) for \(k\ge1\). The parentheses have valuation one. Hence \(v_3(b_k)=e+k-1\) for \(k\ge1\). With \(v_\delta(\delta)=1\), the identity \(\pi^{3^k}-\bar\pi^{3^k}=b_k(\pi-\bar\pi)\) gives \(v_\delta(\lambda^{3^k}-1)=2(e+k-1)+1\). For \(k=0\) the valuation is one.

The two disjoint projective charts modulo \(3^r\) are \([1:b]\) and \([a:1]\) with \(3\mid a\). Their sizes are \(3^r\) and \(3^{r-1}\). In the first chart \(w\) is a unit. In the second it has \(\delta\)-valuation one. The projective return theorem in §4 shows that one may test ordinary equality for each return. Thus the periods are \(3^{\max(1,r+1-e)}\) and \(3^{\max(1,r-e)}\) respectively, with the second chart fixed when \(r=1\). For \(r\ge e+1\) there are \(2\cdot3^{e-1}\) cycles.

| Trace over the same field | \(e\) | Mod 3 | Mod 9 | Mod 27 | Mod 81 | Mod 243 | Eventual count |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(t+18\) | 2 | 2 | 4 | 6 | 6 | 6 | 6 |
| **P-256, \(t\)** | **3** | **2** | **4** | **12** | **18** | **18** | **18** |
| \(t+54\) | 4 | 2 | 4 | 12 | 36 | 54 | 54 |

The comparison traces have the same residue modulo nine, lie strictly inside the Hasse interval and are coprime to \(p\). [Waterhouse's existence theorem, stated as Theorem 2.1(a)](https://arxiv.org/pdf/2406.03399#page=3) supplies ordinary curves over the same field. The comparisons concern their trace polynomials and local quadratic models. No particular alternative curve equation, prime group order or matching generator is assumed.

For P-256 the 18 labels have a concrete interpretation. At \(r\ge4\), take \(z=w/\bar w\bmod27\) on the first chart. In the second, write \(w=\delta(b-(a/3)\delta)\) and cancel \(\delta\) against \(\bar\delta=-\delta\) first. Unit scaling leaves \(z\) unchanged. Every norm-one residue has a unique expression
\[
 z=(5+\delta)^i(13+4\delta)^j \pmod{27},\qquad i\bmod18,\ j\bmod3 .
\]
Multiplication by \(\lambda\equiv13+4\delta\) on \(w\) multiplies \(z\) by \(\lambda^2\), so \(j\) advances by two and \(i\) stays fixed. All 18 labels occur modulo 81 by enumeration. Every direction lifts, and the number of cycles remains 18, so each higher cycle is uniquely labelled. This time the 18 labels are total across the two charts. The previous affine analysis counted 18 per fixed nonzero norm.

## 4. Which scalar information survives?

Before projectivizing, let \(q(w)\) be the complete Frobenius-orbit label. For a fixed direction \(w\), arbitrary scalar residues \(m,l\), and any precision,
\[
 q(mw)=q(lw)\quad\Longleftrightarrow\quad mw=lw.
\]
If \(w\) is primitive, one coordinate is invertible and this is equivalent to \(m=l\) modulo the coordinate modulus. The proof uses the special norm-one phases with real term congruent to one modulo three and covers nonunit coordinates. In particular, a projective return \(\lambda^k w=u w\) forces \(\lambda^k w=w\). Projectivization preserves the return times even though it identifies every unit multiple of the same direction.

This result is about scaling the coordinate **before** assigning its operator. Conjugating an operator by a scalar matrix leaves it unchanged. Neither action gives a map from rational elliptic points. Two separate tests limit possible transfers.

1. **Coordinate tripling.** In the rational group, multiplication by three permutes the points since \(\gcd(n,3)=1\). At coordinate modulus \(3^r\), applying tripling \(r\) times sends every coordinate to zero. Any assignment respecting this tripling even only after taking orbit labels must be constant. No additive assignment or coherent choice of representatives is required. The primitive projective line alone does not carry coordinate tripling since three is not a unit.
2. **Arbitrary rules for the next generator step.** Suppose each level assigns a label to every rational point, reduction is compatible, and the label of \(P+G\) is determined by the label of \(P\) at that same level. On a prime cycle, a repeated label propagates all the way around and forces constancy. Each level is thus constant or injective. At the first nonconstant level all \(n\) labels would have to be children of one parent. A coordinate has nine children, a projective direction has three, and taking Frobenius orbits cannot increase those bounds. This rules out that particular recursive model. It places no restriction on arbitrary encodings with extra state or rules that use higher precision.

## 5. Verification

Run the following in the extracted project with Lean and Mathlib v4.29.1.

~~~sh
lake exe cache get
lake build
python3 -B check_projective_labels.py
python3 -B check_solinas_traces.py
~~~

[PrimeScalarLine](PrimeScalarLine.lean) and [PrimeProjectiveReturn](PrimeProjectiveReturn.lean) prove scalar-line rigidity and equality of return times. [PrimeOrbitFibers](PrimeOrbitFibers.lean), [PrimeCompressedAction](PrimeCompressedAction.lean) and [PrimeScalarTower](PrimeScalarTower.lean) prove the fiber bounds and transfer restrictions under their stated hypotheses. [PrimeProjectiveSolinas](PrimeProjectiveSolinas.lean) verifies the public parameter congruences, identities, and arithmetic of the comparison traces.

The [projective enumeration](check_projective_labels.py) checks 4,372 directions across levels 1 through 7, including the cycle labels from level 4 onward. The [matched comparison](check_solinas_traces.py) tests all three traces at those seven levels. The curve interpretation, general period count and application of Waterhouse's theorem are mathematical arguments outside these Lean modules.

