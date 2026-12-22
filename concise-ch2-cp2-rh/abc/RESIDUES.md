# Which squares of divisors must appear together?

The [least input](FIRST.md) $X_j(v)$ works for the selected heights through $v$. Can one tell from its own divisors that a much earlier comparison failed? Two squarings give an unconditional answer in one direction and an exact test for ordinary abc. **The existence of a missing residue at every required scale remains open.**

Use $S_k$ for the [selected heights](AbcCommonHeight.lean#L18). A height $c$ belongs to $S_k$ precisely when some positive coprime $a+b=c$ has $\operatorname{rad}(abc)^{k+1}<c^k$. All inequalities and residues below concern the recovered counts. Equality means row agreement.

## One selected height forces an entire set of residues

Suppose $c\in S_k$, fix $p=2^t$ and let $j+1=2p(k+1)$. [The selection theorem](AbcFanForce.lean#L63) uses the same $j$ for every such $c$. It works at every higher index too.

There exist a positive gap $r$ between coprime squares $w^2<z^2$, with $4\mid r$ and $c\mid r$, and a start $u=z^{2p}\ge c$. Put

$$
l=pr,\qquad m=p^2r,\qquad v=4^p u .
$$

The start $u$ is selected at $j$. Every residue modulo $m$ that agrees with $u$ modulo $l$ occurs at a selected square in $[u,v]$. For each such square the witnessing sum has a first summand equal to $m$ times an odd count. [This last property](AbcFanRun.lean#L20) concerns the very decomposition that fails the comparison.

Now take **one** positive input $x$ passing through $v$ at index $j$. The [input theorem](AbcFanReturn.lean#L50) supplies the least one and proves the same conclusion for every passing input.

$$
\forall y\equiv u\pmod l,\quad
\exists s\mid x,\qquad u\le s^2\le v,\quad s^2\equiv y\pmod m.
$$

This observation uses no decomposition or prime test on $s^2$. The [recovered divisibility law](AbcFanDivisor.lean#L21) gives $s\mid x$ from $s^2\mid x^2$. With $g=\gcd(s,x)$ one has $gs\mid s^2\mid g^2$. Cancel $g$ to obtain the claim. Taking $y=u+li$ for $0\le i<p$ [forces at least $p$ distinct rows](AbcFanCount.lean#L37). Agreement at two rows would force $p$ to divide the difference between their indices.

### The first two residues from nine

At $k=5$ the selected sum $8+1=9$ gives $288+1=289$ on the outer square. At $p=2$ the new index is $23$. We have $r=288$, $l=576$, $m=1152$ and $u=289^2$. The two heights

$$
289^2=83521,\qquad 577^2=332929
$$

differ by $433\cdot576$. They agree modulo $576$ and differ modulo $1152$. Both $289$ and $577$ must divide every positive input passing through $16u$ at index $23$. This numerical illustration is separate from the Lean proof, which derives [the initial selection](AbcColumnNine.lean#L19) and works at all powers of two.

## How the two readings combine

[Start](AbcFanStart.lean#L21) with an odd second summand $b$. The outer square gives $4ac+b^2=(a+c)^2$. Thus $r=4ac$, $w=b$ and $z=a+c$. Both summands are positive and coprime. The first comparison index becomes $2k+1$.

At an intermediate sum $a+b=c$, write $a=rs$ with $4\mid r$ and $s$ odd. Consequently $b$ and $c$ are odd. [Both squarings](AbcFirstBranch.lean#L67) preserve the failed comparison when the index $i$ becomes $2i+1$.

| Squaring | New sum | New first summand divided by $4r$ |
| --- | --- | --- |
| Inner | $4ab+(b-a)^2=c^2$ | $sb$ |
| Outer | $4ac+b^2=(c+a)^2$ | $sc$ |

Both quotients are odd. For degree $q=2p$ the two lower endpoints are $c^q$ and $(c+a)^q$. Their gap is [exactly $qr$ times an odd count](AbcFanLift.lean#L48). Indeed, each squaring changes a gap $g$ at an odd lower endpoint $x$ to $2g(x+g/2)$, where $4\mid g$. The last factor is odd. This provides precisely one extra factor of two per step.

Write $l=qr$. [Splitting the residue](AbcFanSplit.lean#L49) shows that every target congruent to the lower endpoint modulo $l$ agrees with one of those two endpoints modulo $2l$. The two branches now use step $p(4r)=2l$ and **the same** final modulus $p(2l)=ql$. [The induction](AbcFanStep.lean#L38) fills both classes. The [upper bound](AbcFirstRoom.lean) holds simultaneously because a root at least $4c$ squares to at least four times either new height. [Count induction on the power](AbcFanPower.lean#L20) gives the exact index change.

## The open step

The following two tests are each [equivalent to ordinary abc](AbcFanReturn.lean#L97). The windows in these tests range over **all** positive multiples $r$ of four with $r+w^2=z^2$ and $\gcd(r,w^2)=1$. As above, $u=z^{2p}$, $l=pr$, $m=p^2r$, $v=4^p u$. At a window let $x=X_j(v)$.

* [Residue test](AbcFanTest.lean#L41). For every positive $K$ find one power of two $p$, one positive index $j$ with $Kp\le j+1$, and a threshold. Above this threshold in $u$, the squares of divisors of $x$ in $[u,v]$ cannot cover every lift of $u$ from $l$ to $m$. The Lean statement negates full coverage. It does not invoke a choice of missing representatives.
* [Counting test](AbcFanTest.lean#L27). For every positive $K$ find positive $j,W$ with $KW<j$. For each power of two $p>W$, beyond a threshold allowed to depend on $p$, at most $W$ distinct squares of divisors of $x$ in $[u,v]$ agree with $u$ modulo $l$. The count may grow with the chosen index.

If abc holds, a global input at $j$ is divisible by every least input there. [Its square bounds the observations](AbcFanTest.lean#L53), giving the counting test with $W=1$. Conversely the [next power of two](AbcFanIndex.lean#L18) above $W$ is at most $2W$, so the counting test at $4K$ supplies the residue test at $K$. Applying that test at $K=2(k+1)$ bounds every $c\in S_k$ by its threshold, since $c\le u$. [The height transfer](AbcTail.lean#L85) gives the required uniform multiplier.

There is also a restriction on any proposed threshold. [For every positive $W$ and every $j>24W$](AbcFanMany.lean#L69), nine supplies a power $p>W$ and a window starting at $u\ge2^p$ where all lifts occur. **Every passing input** has more than $W$ qualifying squares there. This is consistent with a threshold depending on $j$ and $p$. Unbounded failure at a fixed original index would require arbitrarily late windows with the same chosen parameters.

[The public laws](AbcFanLaws.lean#L18) include the forced coverage, the lower count at every sufficiently large index, the family from nine and the two equivalences. [The general theorem](AbcReturn.lean#L33) derives them before recording them. [The closed instance](AbcModel.lean#L18) instantiates the same result. No limitation on prime multiplicities enters the construction.
