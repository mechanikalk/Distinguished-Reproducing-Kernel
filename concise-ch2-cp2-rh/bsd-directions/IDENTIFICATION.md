# Does identifying the existing readings suffice?

It suffices to **identify each side** of the rank conjecture for this family under the ordinary rational interpretation. It still leaves a comparison to prove. The product below counts classes of rational readings. The order comes from the whole sequence of prime counts. The same finite trace zero can occur with different answers to both questions.

This is ordinary mathematics about the Lean predicates for $E_d\colon Y^2=X^3+d^3$, $d$ a positive integer. We interpret count rows by nonnegative integers, signed counts and their nonzero fractions by ordinary rational arithmetic, and agreement of rows by equality of their values. We interpret finite residue counts as exhaustive counts modulo ordinary primes. The passage to classical groups and analytic continuation here takes place **outside Lean**.

[The chord comparison](../bsd-reversal/README.md) gives another way to read the classes. At a nonzero distance ask whether a measurement from the other cubic produces this point or its partner. [The resulting count](../bsd-reversal/IDENTIFICATION.md) also gives vanishing tests without a choice of generators.

## Identify the arithmetic reading

Use the same unit, turn and realized graph at the proved reference $-3$. Fix any two live shifts.

1. Keep all nonzero distances $R$ returned by [BNRead](BNRead.lean). Count $R,S$ together when $RS$ or $3RS$ is a rational square. Always include the class of 1, even if no live distance returns it. Call the number of classes $A_d$.
2. Keep all nonzero $V$ for which some rational $B$ passes [BZDual](../bsd-companion/BZDual.lean) with parameters $3d,3d^2$. Count $V,Z$ together when $VZ$ or $-3VZ$ is a rational square. Again include the class of 1. Call the number $B_d$.

These comparisons use products because a nonzero rational and its inverse differ by a square. The first comparison is the product test in [BNDistinct](BNRead.lean), with its two individual exclusions comparing to the class of 1. On the second side it is important to take **all** solutions of the companion equation. Restricting to the actual chord output would keep only square $V$ by [bz_image](../bsd-companion/BZBack.lean).

By [bn_read](BNRead.lean) the first set of live values is precisely the nonzero first coordinates of the first cubic below, since $R=X+d$ and the trace test already holds. Expanding the measured difference in the second test gives the second cubic.
$$
Y^2=R(R^2-3dR+3d^2),\qquad B^2=V(V^2+6dV-3d^2).
$$
These are exactly the two equations paired by [Tate's two-isogeny descent, reviewed by Dixit, Murty and Pathak, §2](https://www.cmi.ac.in/~siddhi/Rank.pdf#page=2). Indeed $a=-3d$, $b=3d^2$, so $-2a=6d$ and $a^2-4b=-3d^2$. The two maps to ordinary square classes send infinity to 1 and the zero coordinate to $3$ and $-3$ respectively. Each image is finite. In each image multiplication by the anchor class pairs all elements without fixed points, since neither $3$ nor $-3$ is a rational square. The two counts above are exactly the sizes of the respective images divided by two. Including the class of 1 takes care of both omitted points. Tate's identity therefore gives
$$
\boxed{A_d B_d=2^{\operatorname{rank} E_d(\mathbb Q)}}.
$$

The division by two on each side matters. For example, [BNPoints](BNRead.lean) is equivalent in this interpretation to $A_d\ge 4$. It needs two distinct classes other than the base class, and $A_d$ is a power of two. Rank two allows $(A_d,B_d)=(4,1),(2,2)$ or $(1,4)$. The first two possibilities already occur at [217](ORDER.md) and [37](THIRTY-SEVEN.md). Thus two such distances suffice to force rank at least two, and the example at 37 disproves the converse.

## Identify the order reading

Use the coefficients $a_n$ of [BYCounts](../bsd-twists/BYCounts.lean) for that same $d$. At $p\nmid 6d$ the discriminant $-432d^6$ is a unit. The affine count, with the one point at infinity restored, gives precisely the good trace. At $p\mid 6d$ the internal rule omits the factor. Thus in the half-plane of absolute convergence, for example $\Re(s)>2$, the prime-power rule and multiplication at coprime indices give
$$
D_d(s)=\sum_{n\ge1}a_n n^{-s}
      = L(E_d,s)\prod_{p\mid 6d} P_{E_d,p}(p^{-s}),
$$
where $P_{E_d,p}$ is the [local denominator of a minimal model, Definition 24.28](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf#page=10). The omitted primes may include ones at which the curve has good reduction. No identification of the two bad-prime sets is needed.

At the center the value of each missing polynomial is nonzero. At a good prime it is $\#E_d(\mathbb F_p)/p>0$, using the smooth reduction and its point at infinity. At bad primes the possibilities are $1,1-1/p,1+1/p$. By [modularity and analytic continuation, Theorems 24.33 and 24.25](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf#page=13), this equality continues to a neighborhood of the center. Consequently
$$
\boxed{\operatorname{ord}_{s=1}D_d(s)=\operatorname{ord}_{s=1}L(E_d,s)}.
$$
This conclusion concerns multiplicity. A nonzero factor generally changes a leading coefficient. Substituting $s=1$ term by term in the initial Dirichlet series is unnecessary.

## What is left?

The classical rank assertion for this family is now precisely
$$
A_dB_d=2^{\operatorname{ord}_{s=1}D_d(s)}.
$$

The two identifications above do not prove this last equation. Neither side was defined from the other. The gap is a relation between the rational solutions on **both** cubics and a global order determined by **all** the counts. There is no need to reconstruct an entire external theory just to state that gap.

[The new Lean statement](../bsd-order/BOClaim.lean) compares these quantities at every depth, using divisibility and two running sums of the coefficients. Its [analytic identification](../bsd-order/IDENTIFICATION.md) justifies this interpretation outside Lean. This formulation needs no exponential or logarithm inside the datum.

For a concrete test of the remaining implication, set $F(t)=\sum_{n\ge1}a_n e^{-nt}$ and $r=\log_2(A_d B_d)$. In ordinary analysis the equation asks for
$$
\int_0^\infty F(t)(\log t)^j\,dt=0\quad(0\le j<r),\qquad
\int_0^\infty F(t)(\log t)^r\,dt\ne0 .
$$
Indeed the Mellin transform is $\Gamma(s)D_d(s)$ initially for $\Re(s)>2$. Multiplying by finitely many local denominators makes $F$ a finite linear combination of dilations of the weight-two cusp form evaluated at $it/(2\pi)$. Exponential decay at infinity and cuspidality at zero give absolute convergence with every logarithmic weight and justify differentiation near 1. The gamma factor is nonzero there. See [Cremona, §2.8](https://wstein.org/edu/Fall2003/252/references/cremona-algs/Cremona-Algorithms_for_modular_elliptic_curves.pdf#page=30) for the transform. This is an external criterion, with no summation or integration assumption in the datum.

The [finite comparison](BNCompare.lean) shows exactly why replacing that global test by either finite order loses information. A proof for all positive $d$ would address this twist family. General elliptic curves and the leading coefficient formula are further questions.

