# When do two orders of prime restrictions keep agreeing?

**Two paths can agree off the critical line. Even agreement after every common continuation can occur off the line.** The crucial distinction is between comparing two particular paths and requiring every path to give the same reading.

Here a path lists the norms of its Gaussian prime restrictions in time order. For example, $1+i,2+i,3,3+2i,4+i,5+2i$ supply $2,5,9,13,17,29$. The prime $3$ itself has norm $9$. We keep the same actual factors on both paths and permute them. A common continuation appends the same factors to both paths, in the same order, at the same shift. Repetition is allowed by the [prime edge](../RHReading.lean#L24) construction.

### Four questions with different answers

| Question | What follows |
|---|---|
| Does one finite trace vanish? | The [internal critical-line theorem](../incidence-line/README.md) forces $s+s^*=1$ for this observable. |
| Do two selected traces coincide? | The extra values can be on or off the line. At a nonzero shift, persistence for every common continuation is equivalent to equality of both transported columns. |
| Do all orders of one fixed collection of norms agree? | Apart from identities valid at every shift, the only extra possibility is on the line, at odd length with all but two norms equal. See the [classification and proof](ALL-ORDERS.md). |
| Do all paths to every common endpoint agree? | [TraceAgreement](../RHTraceZero.lean#L18) and [midpoint_agreement](../RHMidpoint.lean#L33) give exactly $s+s=1$ under the RH reading hypotheses. |

The new [Lean theorem](AgreementReturn.lean#L77) proves the local tests for the second row using the original datum. The examples, formulas for arbitrary words, and fixed-collection classification below use ordinary complex coordinates. They are separate matrix arguments. No identification with analytic zeta zeros is used or obtained.

## 1. Follow the same prime through the two readings

Set $z=(2s-1)^2$ as in the [shift calculation](../RHShift.lean#L18). In complex coordinates, $\operatorname{Re}s=1/2$ exactly when $z$ is real and nonpositive. The special value $z=0$ gives the midpoint $s=1/2$. Each [scaled step](../RHPrimeOrder.lean#L20) first updates the flux, then the amplitude.

$$
H'=H+zU,\qquad U'=nU+H',\qquad
F_n=\begin{pmatrix}n+z&1\\ z&1\end{pmatrix}.
$$

For a path $w=(n_1,\ldots,n_k)$ let $P(w)=F_{n_k}\cdots F_{n_1}$ and $T(w)=\operatorname{tr}P(w)$. The [Lean columns](../RHColumns.lean#L21) are initialized at $(1,1)$ and $(0,1)$. Thus

$$
\begin{pmatrix}U&V\\ H&G\end{pmatrix}
=P(w)\begin{pmatrix}1&0\\1&1\end{pmatrix},
\qquad U-V+G=T(w).
$$

At $z=0$, upper triangularity gives $T(w)=1+\prod n_i$ in every order. An **extra agreement** here means a nonzero root of a trace difference that is not identically zero. Cyclic rotations and reversal preserve the trace identically. They can still change what happens when a new restriction is appended.

## 2. Why the fifth step looked so promising

Compare $(a,b,c,d)$ and $(a,c,b,d)$. In both paths the first and last steps coincide. Only the middle two trade places. Put $J=\left(\begin{smallmatrix}0&1\\-z&0\end{smallmatrix}\right)$. Direct multiplication gives

$$
F_cF_b-F_bF_c=(c-b)J,\qquad
F_dJF_a=\begin{pmatrix}z(d-a)&d\\-za&0\end{pmatrix}.
$$

Taking the trace gives the [four-step gap](../DIAMOND.md#why-the-correction-has-this-form) $z(c-b)(d-a)$. Rotation and reversal reduce every four-step comparison to this form or an identity. Through three steps every ordering already has the same trace.

Now append a common fifth norm $e$. Multiplying once more gives

$$
\Delta_5=z(c-b)(d-a)(z+e+1).
$$

With $(a,b,c,d,e)=(2,5,9,13,17)$ this is $44z(z+18)$. The extra agreement at $z=-18$ lies on the line, at $s=(1\pm i\sqrt{18})/2$. The common trace there is **21,889**. That number is the simplest way to see why this comparison differs from asking for a trace zero.

A sixth norm $f$ gives

$$
\Delta_6=z(c-b)\big[(d-a)(z+e+1)(z+f+1)+ae-df\big].
$$

At the old extra value $z=-e-1$, agreement survives precisely when $df=ae$, provided $b\ne c$. The example needs $f=34/13$. No Gaussian prime has that norm. In fact, for five distinct Gaussian prime norms this equality is impossible. Each norm is a rational prime or the square of an inert rational prime. Different such norms are coprime, so $d$ cannot divide $ae$.

## 3. What changes when we compare more paths?

**Five steps, general order.** Keep exactly the original five primes. Compare

$$
(2,5,9,17,13)\qquad\text{and}\qquad(2,5,17,13,9).
$$

Their trace difference is $4z(z-42)$. The common trace at $42$ is $371\,360\,917$, and $s=(1\pm\sqrt{42})/2$ is real and off the line. For an example inside the open critical strip, $(2,13,17,5,29)$ and $(2,17,5,13,29)$ give $12z(6-7z)$. At $z=6/7$ the two real values $(1\pm\sqrt{6/7})/2$ both lie between zero and one.

**Six steps, just one adjacent swap.** Compare

$$
(13,2,29,17,9,5)\qquad\text{and}\qquad(13,29,2,17,9,5).
$$

The sixth-step formula gives $108z(z^2+16z+68)$. Its two extra roots are $-8\pm2i$. Neither is real. The real parts of the corresponding $s$ are $(1\pm\sqrt{\sqrt{17}-4})/2$, strictly inside the strip and away from its center. The next norm would have to be $65/17$. Both coincidences disappear on every next prime.

**Why the adjacent swap changes character.** Write $U(W)$ for the first amplitude obtained from $(1,1)$ along the remaining path $W$. The same multiplication gives

$$
T(abcdW)-T(acbdW)
=z(c-b)\big[d\,U(W^{\rm rev})-a\,U(W)\big].
$$

Indeed if the top row of $P(W)$ is $(X,Y)$ and its lower left entry is $Z$, reversal gives $zU(W^{\rm rev})=zX+Z$. The two terms coincide up to the factors $d,a$ for a palindromic tail. With $a\ne d$ and $b\ne c$, any extra zero is then a packet amplitude zero. This explains the fifth step, since any single letter is a palindrome. Two distinct final restrictions permit the forward and reverse amplitudes to cancel without either vanishing.

For a direct check of location, the [continuant](../DIAMOND.md#which-quantity-enters-the-third-step) gives $U(W)=\det(zI+B^tB+e_1e_1^t)$ for nonempty $W$, with $B$ upper bidiagonal, diagonal $\sqrt{n_i}$ and superdiagonal ones. The constant matrix is positive definite. All packet roots are negative. The related internal statement is [packet_line](../RHPrimePacket.lean#L92).

## 4. One exact survival test

Keep a pair of paths whose traces agree at the chosen value of $z$. Subtract the products in the ordinary matrix basis. Equal traces say precisely that the two diagonal differences cancel.

$$
D=P(w)-P(v)=\begin{pmatrix}a&b\\c&-a\end{pmatrix}.
$$

Append the same norm $n$ to both. The new gap is

$$
\boxed{\operatorname{tr}(F_n D)=(n+z-1)a+zb+c.}
$$

The proposed norm enters just once. If $a\ne0$, the only candidate is $1-z-(zb+c)/a$. It must actually be an available prime norm. If $a=0$, every norm works when $zb+c=0$, and none works otherwise.

In the Lean basis write $(u,h),(v,g)$ for the column differences. Then $u+g=v$ expresses the old tie, and the next tie is exactly $h+zu=ng$. The [direct test on two readings](AgreementNext.lean#L95) uses only sums, multiplication and equality of rows. Neither division nor an assumption of a new evaluation rule enters the proof.

### Four outcomes at the same point on the line

Each pair below uses $z=-18$ and the same five norms. Each pair has different trace polynomials.

| First path | Second path | What can be appended? |
|---|---|---|
| 2 5 9 13 17 | 2 9 5 13 17 | Nothing preserves the next tie. |
| 2 5 9 13 17 | 5 9 2 17 13 | Only norm 2 works at the next step. |
| 2 5 9 17 13 | 9 17 13 5 2 | Every first norm works. Appending 2 then 5 breaks the tie. |
| 2 5 9 17 13 | 2 5 13 17 9 | Both matrices agree. Every common continuation works. |

For a prescribed longer continuation $L$ the final test is $\operatorname{tr}(P(L)D)=0$. If every intermediate comparison matters, apply that test to **each prefix** of $L$. On the first row, adding 2 gives a gap of $-576$ and adding 17 next restores zero. Rejoining later and staying together throughout are different requirements.

The same distinction applies off the line. At $z=42$ the pair in section 3 needs $5778/2885$, which fails. Cyclically rotating just the second path to $(17,13,9,2,5)$ preserves its trace polynomial. The new gap after one more step becomes $783762(9-n)$. Repeating norm 9 now preserves the tie indefinitely.

### How much evidence guarantees every continuation?

At a nonzero shift, test the current pair, then the three extensions **2**, **5**, **2 followed by 5**. Always restart each test at the same original pair.

1. Ties after 2 and after 5 force $a=0$ by subtraction. Then $c=-zb$ and $D=bJ$.
2. After 2 followed by 5 the gap becomes $bz(2-5)$. Its vanishing forces $b=0$.
3. Thus $D=0$. Every further common product sends zero to zero.

Any two distinct norms work. Lean supplies [actual Gaussian primes of norms 2 and 5](AgreementReturn.lean#L19), [detection](AgreementNext.lean#L57) and [propagation](AgreementNext.lean#L86). At $z=0$ the detection implication fails. Trace equality there can persist even when the two matrices differ.

### Can an extra off-line value pass every one of these tests?

Yes. Cut the six-step comparison in section 3 differently. The following two paths have exactly the same trace difference $108z(z^2+16z+68)$ as that comparison.

$$
(17,9,5,13,2,29)\qquad\text{and}\qquad(13,5,9,17,2,29).
$$

At $z=-8+2i$ the first four restrictions on each side already produce exactly

$$
\begin{pmatrix}-563-756i&-112-44i\\984+128i&109-44i\end{pmatrix}.
$$

The identical final pair $(2,29)$ preserves this equality, as does every common continuation. The common six-step trace is $117427+92950i$. Conjugating gives the other root. This concerns **one pair** at all its common extensions. Other orders of these same six norms distinguish the paths at that shift.

There is a general reason for the example. Rotate a comparison with one adjacent swap to $(b,c,R)$ against $(c,b,R)$. Its trace gap is $(c-b)(P(R)_{21}-zP(R)_{12})$. At $z\ne0$ and $b\ne c$, zero gap is equivalent to $P(R)=P(R^{\rm rev})$ by the reversal identity. Now compare $(R,b,c)$ with $(R^{\rm rev},b,c)$. Their entire products agree. The original adjacent swap between unequal norms has a matrix difference equal to $(c-b)J$ multiplied on either side by invertible matrices. It cannot pass every continuation test at a nonzero shift.

## 5. What can survive indefinitely along a chosen path?

Suppose a step of norm $n$ succeeds. Repeating it always succeeds. This is [gap_repeat](AgreementNext.lean#L27), or in coordinates $F_n^2=(z+n+1)F_n-nI$. Changing to another norm is possible exactly when the current second flux difference vanishes, by [gap_change](AgreementNext.lean#L38).

There is a stronger consequence in complex coordinates. Assume $z\ne0$ and the initial matrices differ. All $F_n$ are invertible, so the difference stays nonzero. At a switch between successful steps, both the old norm and the new one would work. Thus the difference at the switch is a nonzero multiple of $J$. If two consecutive switches enclose $k$ copies of norm $m$, then $F_m^kJ$ is a nonzero multiple of $J$. Consequently $F_m^k$ is scalar.

The upper right entry of $F_m^k$ must vanish. Since $F_m(0,1)^t=(1,1)^t$, that entry is the packet amplitude after $k-1$ copies of $m$. It is 1 for $k=1$. Otherwise section 3 puts its zeros on the critical line. Hence **off the line, an unequal pair surviving every prefix can change norm at most once**. The only way it can continue forever is to settle on a repeated norm. Equal matrices have no such restriction.

More precisely $F_m^k$ is scalar exactly at

$$
z=-(m+1)+2\sqrt m \cos(\pi j/k),\qquad 1\le j<k.
$$

Its eigenvalues have product $m$. Two distinct eigenvalues have equal $k$th powers exactly when their ratio is a nontrivial $k$th root of unity, giving the displayed traces. A repeated eigenvalue cannot work since $F_m$ has a nonzero upper right entry and is then a nonscalar Jordan block. For fixed $z$, the inequality $(\sqrt m-1)^2<-z<(\sqrt m+1)^2$ bounds the possible intervening norms. Thus an infinite tied continuation using infinitely many distinct norms forces $z=0$ or identical matrices.

## 6. Exact checks and proof boundary

The [arithmetic checks](test_agreement.py) run the two Lean updates as integer polynomials, with exact rational evaluation or reduction modulo $z^2+16z+68$. The 120 permutations of $(2,5,9,13,17)$ give 12 trace polynomials. Each of their 66 unordered comparisons has one extra root. There are **26 distinct shifts**, of which 23 are negative. The other three are $33,42,162$.

Continuations depend on where the path ends. Restoring the ten actual orders behind each of the twelve polynomials gives 6,600 unordered path pairs with nonidentical polynomials.

| Outcome at the extra shift | Pairs |
|---|---:|
| No admissible next norm | 4,680 |
| Exactly one next norm | 1,560 |
| Any next norm, some later continuation fails | 180 |
| Every common continuation | 180 |

For this specific five-norm sample, full equality only occurs at $-3,-6,-10,-14,-18$. The six-step example shows why that observation cannot be extrapolated. The script verifies the [complete five-step census](FIVE.md), checks each adjacent-swap formula through all 720 six-step orders of the displayed six norms, and compares exact polynomial greatest common divisors with the [all-orders classification](ALL-ORDERS.md) on 290 multisets.

### What Lean checked

The [entry theorem](AgreementReturn.lean#L77) starts from the [unchanged input](../polarization/RHPolarSelection.lean#L46) of the critical-line development at commit 4fe8bb34e. The same selected solution supplies the two prime norms, the comparison laws for arbitrary instances of NormStep and Diagonal, and the recording of those laws. The [closed example](AgreementModel.lean#L18) uses polar_closed and polar_recover. The [prime selection](../prime-selection/README.md) and [incidence comparison](../incidence-line/README.md) explain what the specified readings measure.

The new theorem is conditional on those steps and readings when applied. It does not postulate distinct rows globally. Applying the older actual-edge and midpoint theorems retains their own reading and axis hypotheses. The new Lean proof does not construct every listed numerical witness internally, classify all multisets or prove that exact return selects this observable uniquely. The first open identification is whether exact return itself singles out this trace comparison. That would require ruling out alternative readings on the very same selected solution.

Run from the RH root with the project's prepared compiler and predecessor archive available for replay.

~~~sh
python3 -B trace-agreement/test_agreement.py
python3 -B trace-agreement/check_agreement.py --inventory
python3 -B trace-agreement/test_audit.py
python3 -B trace-agreement/check_agreement.py --replay
~~~

The [fresh replay](check_agreement.py) verified all three input binders against polar_select and rejected a corrupted proof. It checked 2,774 theorems in the general proof without Lean natural-number arithmetic or the field model, and 5,219 including the closed example. Each new declaration's axiom report was empty. The [inventory](../verification/trace-agreement/summary.json) identifies the inherited 82 host declarations, 14 project primitives and 13 extra recursors, their users and downstream groups. The [kernel ledger](../verification/trace-agreement/kernel.json.gz) records the dependency edges. No replacement for the inherited foundation has been checked with those suppliers disabled. The inventory alone cannot replace fresh replay.
