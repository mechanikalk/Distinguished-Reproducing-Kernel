# What changes in one squaring?

For the [family that misses the gap tests](DISTINCT.md#the-family-that-misses-the-gap-tests), write

$$u_i=2^i,\quad c_i=9^{u_i},\quad b_i=c_i-1=8u_i v_i,\qquad
s_i=\operatorname{rad}(v_i),\quad R_i=\operatorname{rad}(b_i c_i).$$

Every index occurs. A single height [determines](AbcFreshStep.lean#L20) a new factor by $2t_i=c_i+1$. Put $r_i=\operatorname{rad}(t_i)$. The [joint statement](AbcFreshLaws.lean#L19) gives the following results from the same rows.

* The new factor is greater than one and coprime to the entire preceding $b_i$. [Comparing consecutive stages](AbcStage.lean#L60) gives the exact equalities $v_{i+1}=v_i t_i$ and $s_{i+1}=s_i r_i$. Both $t_i$ and $r_i$ are unique up to rows.
* Every divisor of $t_i$ is $1$ modulo $4u_i$. In particular $4u_i<r_i$ and $u_i^i\le s_i^2$.
* A uniform estimate on this family of sums is equivalent to a uniform estimate on individual $t_i$ against $r_i$. **Both estimates remain open.** A proof for this family alone would still leave other coprime sums to handle.

For example, the first heights are $9,81,6561$. The first two factors are $5,41$. The odd parts of the three predecessors are $1,5,205$. These small values illustrate the general argument. They play no role in its proof.

## Why the new primes are large

The same prime has two readings. For $p\mid t_i$, the equation $3^{2u_i}+1=2t_i$ makes $3^{2u_i}$ a negative unit modulo $p$. Neither two nor three is divisible by $p$. How long before multiplication by three restores the unit?

For a prime $p$ and $p\nmid a$, [multiplication and reduction](AbcResidueAction.lean#L29) send each positive row below $p$ to another such row. The recovered inverse lets us cancel $a$. [Form a product](AbcBandProduct.lean#L34) of the rows and [remove any chosen row first](AbcRowProduct.lean#L63). Each removal on the input side pairs with the removal of its image on the other side. No other row can have the removed image. After $p-1$ steps [the products agree](AbcPrimeReturn.lean#L21) modulo $p$ up to the factor $a^{p-1}$. The original product avoids $p$, so [cancellation gives](AbcPrimeReturn.lean#L67) $a^{p-1}\equiv1\bmod p$. The proof uses count induction, residue arithmetic and the prime image test.

Apply this return to $a=3$. [The negative unit](AbcNegativeOrder.lean#L86) forces any return exponent to be divisible by twice the power of two that gave the negative unit. Indeed an odd return would make the two units agree. For an even return, square the base and halve both exponents until the negative unit occurs at exponent one. Hence [the same prime](AbcFreshPrime.lean#L21) satisfies $4u_i\mid p-1$. [Prime induction](AbcStageGrowth.lean#L22) extends the congruence to every divisor of $t_i$, with all repetitions allowed.

Since $t_i>1$, at least one such prime divides $r_i$. Thus $r_i>4u_i$. To [accumulate the gain](AbcStageGrowth.lean#L65), start with $s_0=1$. Write $U=2u_i$. The [next comparison](AbcFreshGrowth.lean#L19) follows from

$$U^{i+1}=U u_i\cdot u_i^i\le r_i^2 s_i^2=s_{i+1}^2.$$

This gives $2^{i^2}\le s_i^2$ without a hypothesis about the sizes of prime powers in the new factor.

## The two uniform estimates

[Both statements](AbcFreshBound.lean#L20) choose a positive multiplier after the positive exponent and before the index. There is no restriction on multiplicity.

$$\begin{aligned}
&\forall k\ \exists C_k\ \forall i\quad c_i^k\le C_k R_i^{k+1},\\
&\forall k\ \exists H_k\ \forall i\quad t_i^k\le H_k r_i^{k+1}.
\end{aligned}$$

**From individual factors to the chain.** Fix $k$ and take $H=H_{4k}$. [Multiply the individual estimates](AbcFreshBound.lean#L34) using the two exact product identities. This gives $v_i^{4k}\le H^i s_i^{4k+1}$. Since $i\le\omega(v_i)$, the [cost per prime](DISTINCT.md) supplies $B$ independent of $i$ with $H^i\le B s_i$. Consequently $v_i^{2k}\le B s_i^{2k+1}$ for $B\ge1$. The [transfer from the odd part](AbcFreshBound.lean#L59) absorbs the remaining power of two. Uniqueness of the sum and radical extends the result to every reading of the height.

**From the chain to individual factors.** Use the chain at the **next** height and exponent $2k+1$. Since $R_{i+1}\mid6s_i r_i$ and $s_i\le c_i$,

$$ c_i^{4k+2}\le C_{2k+1}(6r_i c_i)^{2k+2}.$$

[Cancel the powers of $c_i$ and descend](AbcFreshDescent.lean#L18). Using $t_i\le c_i$ and $C_{2k+1}\ge1$ gives [one admissible multiplier](AbcFreshReverse.lean#L22) $H_k=C_{2k+1}6^{k+1}$.

The congruence controls the size of each prime when it first appears. It leaves open how much of $t_i$ can consist of repetitions of such primes. That is the missing estimate even on this particular sequence.
