# Running research list

**Active goal · [Prove Hilbert–Pólya from the datum](hilbert-polya/README.md).** Extend the recovered paired comparisons and determine what spectral structure they force. The full target requires a self-adjoint operator constructed independently of the zeros. Prove that its spectrum gives exactly the nontrivial Riemann zeta zeros, including their multiplicities. The [internal RH theorem](incidence-line/RHIncidenceLine.lean#L61) proves the critical line for every admitted finite observation. The [signed comparison](hilbert-polya/HPSigned.lean#L40) separates the two orientations of the same graph witness by their whole-column outputs. The [two-step example](zeta-axis/IDENTIFICATION.md#L72) already rules out taking every finite trace zero as a zeta zero.

For each entry, keep the first unsettled question visible. Add a dated note when a proof, counterexample or change of direction alters it. Link the exact theorem and its checks before marking a result proved. The working copy's `DATUM-DRIVEN-LEAN-DEVELOPMENT.md` governs each investigation. External conjectures guide the questions. They supply no premises.

## Four new topics

### 1. Simplicity of the nontrivial zeta zeros

Does $\zeta'(\rho)\ne0$ at every zero with $0<\Re\rho<1$? The [open continuant argument](LOOPS.md#L59) separates roots of each finite trace polynomial in ordinary real coordinates. Two distinct modes can still meet in a limit.

**First test.** [One midpoint reading](hp-midpoint/HMSimple.lean#L59) fixes an eigenstate by weighted rows at a fixed eigenvalue on the family determined by that observation. The [finite converse](hp-return/HNExact.lean#L69) supplies a state for every trace zero on each nonempty order. The [first-order return test](hp-variation/HRSlope.lean#L96) forces a nonzero change given by the measured mass divided by the adjoint midpoint. The [arithmetic comparison](hp-coefficient/HVRealize.lean#L79) proves that the linear coefficient of the finite trace is this change and is live at every zero. The [signed weights](hp-weight/HWShare.lean#L60) are positive and independent of the chosen eigenstate at each signed value. At [prime powers](hp-repetition/HXPower.lean#L20) the count fixes each signed weight exactly. Does separation survive comparison across orders on a common domain? To conclude simplicity one would also need the correspondence between dimension and order of vanishing.

### 2. Montgomery’s pair correlation conjecture

After scaling positive zero ordinates to mean spacing one, do pairs of distinct indices have limiting density
$1-(\sin(\pi u)/(\pi u))^2$ in their difference $u$? Keep multiplicities, even when different indices yield the same ordinate.

**First test.** Derive the counting scale and an exact formula for a smoothed sum over pairs from the same finite spectral family. Separate the contribution of equal indices before estimating correlations.

### 3. The Gaussian unitary ensemble (GUE) conjecture

Do the local statistics of the unfolded ordinates agree with the GUE bulk limit at every order? For $k$ distinct indices the predicted density is
$\det[K(u_a-u_b)]_{a,b=1}^k$, with $K(u)=\sin(\pi u)/(\pi u)$ and $K(0)=1$.

**First test.** Use the same scaling as for pairs and examine triples. The determinant contains the term $2K(u_1-u_2)K(u_2-u_3)K(u_3-u_1)$. Reproducing the pair statistic alone leaves that three-point comparison open.

### 4. Yang–Mills existence and mass gap

Construct a nontrivial quantum Yang–Mills theory on $\mathbb R^4$ for each compact simple gauge group and prove a positive gap above its vacuum. The [separate finite radial calculation](../v2/research/yang-mills/README.md) gives a sharp excitation gap of $1/2$ in its own normalization.

**First test.** Derive the physical time generator and its scale. Test the bound on gauge-invariant excitations outside the radial sector and under refinement in fixed physical units. The continuum construction and a uniform positive gap both remain open.

## Other open questions

| Topic | Question | First comparison |
| --- | --- | --- |
| Legendre’s conjecture | Is there a prime strictly between $n^2$ and $(n+1)^2$ for every positive integer $n$? | Compare prime counts at both endpoints. Determine what would rule out an empty interval. |
| Landau’s fourth problem | Are infinitely many $n^2+1$ prime? | Use the norm of $n+i$. Quantify how often a Gaussian prime occurs with this one coordinate fixed. |
| Odd perfect numbers | Can an odd positive $n$ satisfy $\sigma(n)=2n$? | Follow the prime powers forced by each divisor sum and test whether the same finite factorization can absorb them all. |
| Gauss circle problem | For $a^2+b^2\le X$, is the integer lattice count $\pi X+O_\varepsilon(X^{1/4+\varepsilon})$ for every $\varepsilon>0$? | Keep representation multiplicities when passing from Gaussian norms to a count. Isolate the boundary error. |
| abc conjecture | For every positive integer $k$, does $c^k\le C_k\operatorname{rad}(abc)^{k+1}$ hold uniformly for coprime positive $a+b=c$? | Determine what bounds the excess at arbitrary multiplicity. The multiplier may depend only on $k$. |
| Hall’s conjecture | For distinct positive integer powers $y^2$ and $x^3$, how small can their difference be relative to $x^{1/2-\varepsilon}$? | Identify which constraints on the cubic readings survive for unrestricted integer pairs. |
| Direction of information loss | Which operations become irreversible when only certain readings are retained? | Revisit the [exceptional cubic pair](joint-reflection/EXCEPTION.md) with the [doubled input](RHProbe.lean#L22). Distinguish losing a distinction in one observation from losing it under every allowed comparison. |

## Research log

- **2026-12-18** · Opened the list and selected Hilbert–Pólya. Began with the self-adjoint and skew-adjoint laws on one recovered plane, then tested two modes of the same relation in opposite orders. The spectral identification with zeta remains open.
- **2026-12-18** · [First extension](hilbert-polya/HPReturn.lean#L19) and [proof checks](hilbert-polya/README.md#verification). The same witness survives reversal. At a live input its two signed columns agree only at zero displacement. Distinct squared shifts force both mixed pairings to vanish. Next, determine whether transport supplies the orientation before the two slots are paired.
- **2026-12-18** · [Paired transport](hp-transport/HTReturn.lean#L31) and [proof checks](hp-transport/README.md#verification). A single relation for each graph retains the two signs as orthogonal states and preserves the zero mode. One live crossing forces the two weights to agree. On a [repeated edge](hp-transport/HTEdge.lean#L56), the full paired tables produce an extra zero state and distinguishable outputs for the same input. Next, recover the space of observable directions from the original comparisons and keep the join visible.
- **2026-12-19** · [Observable action](hp-observable/HOReturn.lean#L27) and [proof checks](hp-observable/README.md#verification). On a repeated edge the observed families are exactly the [domain and range of the earlier forward relation](hp-observable/HOForth.lean#L54). The restricted action equals its algebraic adjoint. Its two eigenvalues satisfy $h^2=1+pp^*$, exactly where the shift fails to be invertible and the one-step diagonal sum vanishes at $d=ih$. Next, compare observations before and after joining at a common vertex.
- **2026-12-19** · [Prime walks](hp-prime/HJReturn.lean#L21) and [proof checks](hp-prime/README.md#verification). At a prime endpoint the original trace vanishes exactly at the two signed values under $d=ih$. At each such displacement exactly the odd powers repeat the zero and admit a [visible midpoint](hp-prime/HJSight.lean#L21). The recurrence and the operator criterion are derived separately. Next, test whether joining at a vertex produces independent states or repeat readings of the same state.
- **2026-12-19** · [Joined actions](hp-join/HKReturn.lean#L31) and [proof checks](hp-join/README.md#verification). For every finite order, keep the common vertex free and close the outer ends of two copies. The action on the observed space is total, is unique by rows and equals its algebraic adjoint. Its visible eigenvalues correspond exactly to zero diagonal sums. At the norm-two prime, the square misses both signs at the midpoint and the cube sees both again. Next, test which directions are missed by all successive midpoint readings.
- **2026-12-19** · [Midpoint readings](hp-midpoint/HMReturn.lean#L35) and [proof checks](hp-midpoint/README.md#verification). The successive observations determine a family on which the action still equals its algebraic adjoint. Every eigenstate is visible and yields a trace zero. At the same value two such states differ by a unique nonzero factor by rows. The converse holds at primes. Next, test the converse on both copies of a general order.
- **2026-12-19** · [Finite converse](hp-return/HNReturn.lean#L40) and [proof checks](hp-return/README.md#verification). For each nonempty order the determined family retains exactly the original visible eigenpairs. The trace vanishes precisely at its eigenvalues and never at zero shift. The [next comparison](hp-return/README.md#next-comparison) asks which boundary change at the midpoint recovers the trace value even when the midpoint position vanishes.
- **2026-12-19** · [Full finite trace](hp-source/HQReturn.lean#L31) and [proof checks](hp-source/README.md#verification). A unique change at the join returns the position and the outgoing boundary reading. It agrees with two independent unit trials on that graph and recovers every value of the arithmetic trace. On the square of $1+i$ at $z=-3$ the position alone admits every scalar, while the pair selects $-4$. Next, compare the trials at two displacements.
- **2026-12-19** · [Measured first variation](hp-variation/HRReturn.lean#L33) and [proof checks](hp-variation/README.md#verification). Pairing two shifts retains the boundary terms. At a trace zero, a source returns the position with no jump exactly when it is orthogonal to the original state. Using the state itself forces one nonzero jump by rows. Next, mark one cell on both traversals and compare its contribution to moving the cut.
- **2026-12-19** · [Arithmetic first coefficient](hp-coefficient/HVReturn.lean#L35) and [proof checks](hp-coefficient/README.md#verification). The two-shift recursion on a single prime order fixes the coefficient even when the shifts coincide. It returns both changed boundary readings. At a zero its product with the adjoint midpoint gives the positive mass, so the coefficient is nonzero. Next, compare the fraction of mass seen at the midpoint with the weight of the signed state and track it under repetitions.
- **2026-12-19** · [Signed projections](hp-weight/HWReturn.lean#L30) and [proof checks](hp-weight/README.md#verification). Separate slot tests force equal masses. At a finite zero each sign has weight $v/(2t)$. The projected components add to the position projection on every test. At $1+i$ the pair recovers the unit observation. The [seventh-power calculation](hp-weight/SEVENTH.md) exposes a cubic obstruction to completeness over a quadratic tower. Next, trace the missing directions through the observation and its successors.
- **2026-12-19** · [Prime repetition](hp-repetition/HXReturn.lean#L32) and [proof checks](hp-repetition/README.md#verification). A returned trial supplies a signed square root of every aligned finite trace zero. At any power of one prime the trace coefficient is the repetition count times the second position. At each zero the two signs together have weight $1/a$ at count $a$. The [seventh power](hp-repetition/HXSeventh.lean#L42) leaves exactly $6/7$ of the unit mass. Next, compare sums of distinct signed components against the unit on a single observed space.
