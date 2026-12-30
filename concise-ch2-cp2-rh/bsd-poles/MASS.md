# How much cancellation is necessary on the observed scales?

**Mathematical argument awaiting Lean formalization.** This uses only the existing prime columns, their products and finite sums in ordinary coordinates. The [finite checks](test_mass.py) are separate from the [Lean entry point](BPoReturn.lean).

Fix the actual mask $h\ne0$ and a depth $i\ge0$. Write $G=D^i F$ for the corresponding divisor reading of the [original coefficient](../bsd-general/BUProduct.lean). Keep any fixed extra exclusions by restricting to indices coprime to a positive integer $b$. Take $b=1$ for the original row. Define

$$
M_\pm(N)=\sum_{\substack{n\le N\\(n,b)=1}}(N+1-n)\max(0,\pm G(n)).
$$

The signed test uses $M_+-M_-$. The following statements concern the two contributions separately.

* Even without a rational point, $M_++M_-$ exceeds a fixed positive multiple of $N^2$ infinitely often at $N=2d^2$, $d=4^j$.
* If one retained index $t$ satisfies $G(t)<0$, **both** contributions exceed a fixed positive multiple of $N^2$ at the same arbitrarily large endpoints $N=2td^2$, $d=4^j$.
* In particular a row with no negative entry fails the signed test. Whenever there is a negative entry, the negative reciprocal weight is unbounded. Thus unbounded negative weight by itself only detects the existence of a negative entry on these rows. This last assertion is for a fixed restriction. A new restriction might exclude the witness.

Whenever there is a pole, [the ratios seen in its span](BPoExact.lean) include every $d$ here. The endpoints have $d\mid N$ and a fixed value of $N/d^2$. Taking $b=2$ reads the odd terms used in the [moving slice](BPoMoving.lean).

## Use the first nonzero entry at each prime

Set $c=i(i+1)/2$, $B=2(c+1)$ and $q=hbt\,B!$. In the unconditional argument take $t=1$. Only the property that $q$ covers the exclusions, $t$ and $1,\ldots,B$ matters. For $p\nmid q$ write $a=F(p)$. At $p$ each divisor pass adds one. At $p^2$ it adds the preceding value at $p$ and one. The [column recurrence](../bsd-general/BULocal.lean) therefore gives

$$
G(p)=a+i,\qquad G(p^2)=a^2-p+ia+c.
$$

Take $s(p)=p$ if $G(p)\ne0$ and $s(p)=p^2$ otherwise. This is the [existing choice of branch](../bsd-slices/BSlFirst.lean). In the second case $G(p^2)=c-p$. Integrality in the first case and $p>B$ in the second give

$$
\frac{|G(s(p))|}{s(p)}\ \ge\ \frac1p\left(1-\frac cp\right).
$$

For squarefree $u$ coprime to $q$ let $s(u)=\prod_{p\mid u}s(p)$, with $s(1)=1$. The inputs can be read back by retaining one copy of each prime in the output. Thus all outputs are distinct and $u\le s(u)\le u^2$. The [product law](../bsd-slices/BSlProduct.lean) yields

$$
\frac{|G(s(u))|}{s(u)}\ge\frac1u\left(1-\sum_{p\mid u}\frac cp\right).
$$

## Count the loss once

Write $H_X=\sum_{n\le X}1/n$ and $R_X=\sum_{n\le X,(n,q)=1}1/n$. Sending $n$ to the last $m\le n$ congruent to one modulo $q$ gives at most $q$ inputs per output and $1/n\le1/m$. Hence $H_X\le qR_X$.

Among the terms of $R_X$ the weight of multiples of $p^2$ is at most $R_X/p^2$, by removing $p^2$. The analogous bound for multiples of $p$ is $R_X/p$. Discarding nonsquarefree terms and paying the loss $c/p$ on each remaining factor therefore costs at most

$$
R_X(c+1)\sum_{B<p\le X}\frac1{p^2}
\le R_X(c+1)\sum_{m>B}\left(\frac1{m-1}-\frac1m\right)=R_X/2.
$$

The sum may be stopped at $X$ for the same upper bound. We obtain the finite inequality

$$
\sum_{\substack{u\le X,\ (u,q)=1\\ u\ {\rm squarefree}}}
\frac{|G(s(u))|}{s(u)}\ge\frac{H_X}{2q}.
$$

## Read the same endpoints in both signs

Let $Z_j$ be the sum of $|G(s(u))|$ over **all** the selected indices $s(u)\le16^j$. Take $X=4^k$, so $s(u)\le16^k$ for all inputs through $X$. Each doubling adds at least $1/2$ to the harmonic sum. Group the outputs above one into intervals $(16^{j-1},16^j]$. Then

$$
\frac{1+k}{2q}\le 1+\sum_{j=1}^k\frac{16 Z_j}{16^j}.
$$

Consequently $Z_j\ge16^j/(64q)$ for arbitrarily large $j$. Otherwise the right side is eventually bounded by a fixed constant plus $k/(4q)$, violating the inequality.

Put $d=4^j$ and $N=2td^2$. When $t=1$, every selected $s(u)\le d^2$ has weight at least $N/2$, so $M_++M_-\ge N^2/(256q)$ at these endpoints. If $G(t)<0$ then $t>1$. Pair each selected $s(u)$ with $t s(u)$. All pairs are disjoint because the selected indices are coprime to $t$. They all avoid $b$, and both terms have weight at least $N/2$. The product rule gives opposite signs and $|G(ts(u))|\ge |G(s(u))|$. Thus at the same endpoints

$$
\min(M_+(N),M_-(N))\ge\frac N2 Z_j\ge\frac{N^2}{256tq}.
$$

For the negative reciprocal weight take all $u\le X$. At least one member of each pair contributes $\ge |G(s(u))|/(t s(u))$ to that weight through $tX^2$. The lower bound $H_X/(2tq)$ follows. The same holds for the positive weight.

## What would decide fading?

To establish [BOThin](../bsd-order/BOThin.lean) the difference must be small at **every** sufficiently large endpoint for each requested accuracy. For instance if $G(t)<0$ and the signed test passes, then on the simultaneous endpoints above the relative discrepancy $|M_+-M_-|/\min(M_+,M_-)$ tends to zero. A discrepancy bounded away from zero there would refute fading at that depth. Nothing here determines the discrepancy. The equality between that depth test and the existence of independent choices remains open.

For the recovered $y^2=x^3+8$ after one pass, $G(7)<0$. Use the pole at $-7/4$, take $d=16$ and retain the odd terms. The identical positive factor $dG(d)=16$ multiplies each sign separately when moving to the slice of indices $16$ times an odd number.

| Odd endpoint $m$ | Positive | Negative magnitude | Difference | Moving endpoint $16(m+1)-1$ | Moving difference |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | 35,744 | 32,618 | 3,126 | 4,111 | 50,016 |
| 512 | 180,424 | 188,626 | −8,202 | 8,207 | −131,232 |

The [exact checks](test_mass.py) use six nonsingular equations at depths zero through four, $b=1$ and $X=96$. They exercise 1,291 squarefree inputs, including 102 with several prime factors, 164 uses of the prime-square branch and 616 signed pairs. They check the inequalities for finite samples. They do not establish any tail statement.
