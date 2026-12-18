# From kernel nodes to a spectral test

This note follows the two primary papers by Karl J. Kreder III. The numbering below uses printed pages. The SHA-256 hashes identify the editions used. Neither PDF is a build input.

| Paper | Edition and file | SHA-256 |
|---|---|---|
| *The Distinguished Reproducing Kernel on the Dual Pair CH²/CP²* | July 2026, §5 and §7, 13 pages | `9bd882d9df4a444571c7c2ca824e0bc02a59fa01b83f6073101298d879d08cc3` |
| *Gaussian-Rational Arithmetic Nodes on CH² and Their Compact Dual on CP²* | June 2026, `papers/prime-equation/pdf/primes_sriram.pdf`, 29 pages | `b58646642628e5600ab09fce2e1a07b84ca80f8aa7235af13040198851cd13fa` |

## One parameter, two boundary exponents

The July paper, equations (15), (16), (23) and (24), gives \(\nu=2s-2\) and \(C=\nu(\nu+2)\). Write \(t=1-s\) and use \(T\) for the Mellin scale to avoid a clash of names. The [Weyl fibre theorem](RHWeyl.lean#L25) shows that if \(C=C(s)\), then

\[
                    C(a)=C\quad\Longleftrightarrow\quad a=s\ \lor\ a=t.
\]

It cancels the two doublings and the minus sign. The resulting pair has known sum \(1\) and product \(st\). The [unordered pair argument](RHBalance.lean#L86) factors the difference of products and uses the derived absence of zero divisors. The two answers coincide at the midpoint. The proof never restricts the parameter to the critical line.

The [exponent calculation](RHWeyl.lean#L72) realizes the algebra in Proposition 7.1, p. 10.

| | First channel | Second channel |
|---|---|---|
| Mellin exponent | \(a=s-1=-t\) | \(b=-s\) |
| Boundary exponent for \(T=\delta^{-2}\) | \(x=-2a=2t=-\nu\) | \(y=-2b=2s=\nu+2\) |

Thus \(x+y=2\), \(xy=-C\), and \(a^*=b\) holds exactly when \(s+s^*=1\). Reflection exchanges the two columns. The [finite boundary test](RHWeyl.lean#L106) uses the very same state after this exchange. These statements concern the exponents. Analytic powers, the theta series and the Mellin integral have yet to be constructed internally.

Theorem 5.3 in the July paper includes \(\tau=0\). The finite boundary result here gives a strict inequality in the usual complex interpretation and excludes that midpoint. Section 7.5, p. 11, distinguishes matching a coordinate from proving that zeros of a meromorphic continuation belong to the self-adjoint spectrum.

## The two denominator equations

The June paper defines a node before it projects to a denominator class. For points in the ball write \(qx=p\), \(sy=r\), with \(q,s\) nonzero scalars. Write \(D=qs^*\) and \(\Delta_\pm=D\pm\langle p,r\rangle\). The [homogeneous pairing](RHNodes.lean#L20) gives

\[
         \Delta_\pm=D(1\pm\langle x,y\rangle).
\]

The [two table equations](RHNodes.lean#L48) follow in the normalization fixed by the selected unit,

\[
          D^3 K(x,y)=\Delta_+^3,\qquad
          \Delta_-^3 L(x,y)=D^3.
\]

Here \(K\) is the compact table and \(L\) the reciprocal table. We use the **positive** compact exponent of Definition 2.1 in the July paper. Substitution in the denominator alone, as printed in the June paper §12.1, gives a different compact expression. Both node equations retain the unit. For \(y=x\) and \(s=q\), [gap positivity](RHNodes.lean#L76) and the second equation give the June paper's Lemma 2.3 and Proposition 2.4 in this normalization. The mixed equation is the calculation in Remark 9.3. These are statements about all scalar presentations. The proofs do not require a lattice or reduction to lowest terms.

The [independent arithmetic branch](NATIVE.md) now recovers the Gaussian lattice from finite sums of central scalar symmetries with definite adjoint sign. It proves the four-unit calculation, denominator coverage, independence of the denominator class for Bézout-certified presentations, the two ordered factor classes criterion, and an explicit first prime node. This gives internal versions of the arithmetic results in §§3–5. [Division with remainder](RHDivision.lean#L52) now yields [the product property of primes](RHGCD.lean#L88). For a ball point, [any nonzero clearing mark](RHReduce.lean#L70) yields a reduced presentation. The [factorization laws](RHUnique.lean#L140) now recover unique prime multiplicities in either orientation. Two nonzero elements give the same counts precisely when they differ by a unit. For §§6–8 a sum over nodes can count the same denominator many times. A sum over denominator classes must account for that distinction.

## Recovering the denominator class from contacts

There is a second way to reach the arithmetic question in the June paper. Start at the recovered origin. Use the frame move and a motion passing the two-step interchange test. Let \(S\) consist of all points reachable by these moves. The [image order](RHImages.lean#L54) reverses divisibility. In particular, a paired motion sending the unit to \(q\) gives the same image of \(S\) as one sending it to \(s\) exactly when \(q,s\) differ by a lattice unit. The [immediate proper images](RHImmediate.lean#L37) are precisely the images belonging to irreducible classes.

For a point \(x\), [test the two coordinates by contact](RHClearing.lean#L24) after moving the unit to each reachable mark. The set of marks passing both tests is \(qS\) for any certified presentation with denominator \(q\). The [class theorem](RHStrata.lean#L76) proves that grouping certified points by equality of their observed sets is exactly grouping them by denominator class. [Every immediate image](RHStrata.lean#L55) has a representative with numerator \(e\). [The point criterion](RHReduce.lean#L95) characterizes prime presentations at every ball point without assuming a presentation in advance. This gives a geometric way of indexing the prime classes. It leaves the problem of counting or weighting the points in each class open.

## What an off-diagonal pair measures

Take a prime step \(s=pq\) between two marks and put \(x=1/q,\ y=1/s\). The [mixed reading](RHRead.lean#L71) recovers \(qs^*\) from \(K(x,y),L(x,y)\). Add either compact diagonal to those entries. With the pairing linear in its first variable the [resulting ratios](RHRead.lean#L160) are

\[
 \frac{\langle x,x\rangle}{\langle x,y\rangle}=p^*,\qquad
 \frac{\langle y,y\rangle}{\langle x,y\rangle}=\frac1p.
\]

The [full calculation](RHEdge.lean#L101) includes the first step from a unit. There we can use \(K(x,x)\) although \(x\) lies outside the open ball. Both formulas hold for either choice of the quarter-turn. The ratio of their outputs is the [invariant scale](RHWeight.lean#L29) \(N(p)>1\). At \(p=1+i\) the scale is two and the [positive normalization](RHDirection.lean#L64) squares to \(i\).

This gives a weight for a pair of images directly from the comparisons. On a mark \(s\), multiplication by \(1/p\) returns \(q\), while multiplication by \(p^*\) reaches \(N(p)q\). The latter is the [adjoint for scalar multiplication](RHAdjoint.lean#L21). An adjoint of a shift on functions of images would depend on a pairing on that function space. These formulas alone give no such identification.

## Testing the arithmetic transfer

The June paper §12.3 proposes \(A(s)|q\rangle=\sum_\pi N(\pi)^{-s}|q\pi\rangle\). The coefficient at the unit has no incoming term. The coefficients at grade one depend only on that zero coefficient. Induction on total factor count, including multiplicities, gives zero everywhere for a fixed vector. The [generic proof](RHForward.lean#L37) allows arbitrary weights and finite sums, even with omissions or repetitions. The [proof from the contact datum](RHTransfer.lean#L82) now derives the ordering for the actual prime edges and constructs the full finite sum. The [predecessors](RHLevels.lean#L49) are indexed up to unit multiples, so repeated factors contribute a single incoming class per distinct prime. The [fixed equation](RHTransfer.lean#L33) has only the zero solution. This excludes a nonzero fixed vector for any realization with that forward support and ordinary pointwise row sums. Constructing the analytic weights and any regularized determinant is separate work. The conclusion also applies to diagonal changes of weights that preserve the same forward support.

A two-state calculation isolates the issue in Theorem 12.2. Truncate by norm at \(2\). The classes are \([1]\) and \([1+i]\). At \(s=2\) the forward shift has the matrix

\[
                A=\begin{pmatrix}0&0\\1/4&0\end{pmatrix},
       \qquad \det(I-A)=1,\qquad (1-2^{-2})^{-1}=4/3.
\]

For any finite norm cutoff the matrix is strictly triangular because multiplying by a prime increases the norm. This contrasts with a **diagonal** matrix on prime labels, whose inverse determinant is the finite Euler product. The finite calculation does not define a regularized infinite determinant. It shows why unique factorization alone cannot justify the proposed identity. On the one-sided shift the adjoint also kills the vector at the unit. A nonzero rescaling of the weights cannot make \(AA^*=I\) there.

There is a second issue between Theorems 12.2 and 12.5, pp. 14–15. If \(Z=1/D\), then wherever both sides are finite and \(DZ=1\), [neither factor vanishes](RHForward.lean#L62). In a meromorphic identity a zero of \(D\) gives a pole of \(Z\). A zero of \(Z\) would require a pole of \(D\). The inference to \(D=0\) needs a different determinant identity. Self-adjointness for a family by itself does not fix the parameters where an eigenvalue equals one.

## A finite calculation using the off-diagonal cells

The [prime path test](README.md#a-finite-test-on-prime-paths) uses both ratios above in one transfer. This is an exploratory choice. Its boundary equation on one edge of norm \(n\) is \(z+1+n=0\), where \(z=(2s-1)^2\). A path of any finite length satisfies an energy identity forcing every boundary root onto the line. This proof uses the two table ratios on the arithmetic walk and is independent of the earlier radial recurrence.

The [order test](RHPrimePaths.lean#L55) limits the interpretation. Taking distinct prime norms \(n,m\) in opposite orders changes the terminal amplitude, after multiplication by the common denominator, by \(m-n\). Consequently, the amplitude obtained by choosing a single path fails to define a function of the terminal denominator. Any proposal for combining paths must specify how an incoming family contributes to the next value and prove the resulting energy or determinant law.

The [two and three prime calculations](DIAMOND.md) show how the ordered transfer separates from its trace. The [independent arithmetic proof](RHEuler.lean#L107) indexes the denominator images by finite assignments of prime counts in both directions. This resolves the multiplicity of the indices before choosing a weight. A sum over ordered paths gives a different multiplicity even when all corresponding amplitudes agree.

## Remaining mathematical task

The June paper's Targets 9.2, 10.1 and 11.2, pp. 9–13, give a useful formulation. Construct a spectral quantity on the full arithmetic system from the **off-diagonal** node equations. Prove a correspondence that sends every nontrivial zero of the completed Gaussian denominator zeta to the admissible spectral locus. The finite route needs a justified packet exhaustion, a normalization with controlled zeros, and a limit theorem preserving the zero constraint. Neither the radial boundaries nor the new path boundaries have been identified with a convergent exhaustion for that zeta function. A common Weyl symmetry does not supply that identification.

If the Gaussian zero theorem is established, Theorem 9.1 uses the product \(Z_K=\zeta L(\,\cdot\,,\chi_{-4})\) in the strip. Holomorphy of the second factor there suffices for the zero inclusion from \(\zeta\). Division by a possibly vanishing factor is unnecessary.
