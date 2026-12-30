# Repetitions in the gap of two powers

**Ordinary abc remains open.** [The public statement](AbcDirectLaws.lean) combines two facts. Every coprime sum supplies an exact measurement of the repetitions created by taking powers. A common bound on this measurement on [one restricted family of squares](#the-question-still-open) would suffice for ordinary abc. The construction also [exhibits members of this family](AbcDirectWitness.lean) for every choice of the two cutoffs.

## The question still open

Fix a count $H\ge 2$. For each positive count $k$, can we find one positive $N$ such that

$$ (cU)^{k+1}\le r^{k+1}c $$

for every [case below](AbcDirectRare.lean)? Here $a+b=c$ is a coprime sum of positive counts, $r=\operatorname{rad}(abc)$ and $q=a+c$. All of the following must hold together.

* The gap $b$ is odd. The quotient $q$ and one of $a,c$ are squares. Their roots return to one modulo every positive count through $H$.
* Two [residue comparisons](AbcDirectProbe.lean) at cutoff two fix $U$. In this family $U=q/\operatorname{rad}(q)$. Every prime through $H$ misses $U$ and $q\mid U^2$.
* Both $U>N$ and $cU>Nr$ hold.

[The equivalence](AbcDirectRestricted.lean) holds separately at each $H\ge2$. The forward implication uses ordinary abc as a hypothesis. The reverse implication uses the displayed estimate as a hypothesis. The public theorem proves the equivalence and supplies examples satisfying every restriction. It supplies neither bound outright. A failure for one proposed $N$ would only rule out that $N$. A counterexample to this criterion would need a fixed $H,k$ and failure for every positive $N$.

## What changes under composition

The [earlier power construction](FOLD.md) moved the endpoints into prescribed residue classes. Instead start at any $a+b=c$ and compare the two existing readings of the gap, its size and the visits after the first visit to each immediate image. Write $R(h)=h/\operatorname{rad}(h)$ for this second reading.

For each positive degree $d$, [construct](AbcDirectData.lean)

$$x=a^d,\qquad z=c^d,\qquad x+y=z,\qquad bq_d=y,\qquad R(b)U_d=R(y).$$

The divisibility $b\mid y$ gives the inclusion of repeated factors. [Counting the same visits](AbcDirectRepeat.lean) gives, with $s_d=\operatorname{rad}(xyz)$,

$$r q_d=s_d U_d,\qquad U_d\mid q_d,\qquad r z\le s_d(cU_d)\le d r z.$$

The two inequalities [come from](AbcDirectScale.lean) $z\le c q_d\le dz$. [All seven outputs](AbcDirectAll.lean), including $xyz$, are unique up to row agreement. [Taking two powers successively](AbcDirectStep.lean) multiplies the two measured factors because the repeated part of the intermediate gap cancels. Thus $d\mid D$ implies $U_d\mid U_D$. These statements include composite degrees and degrees dividing $b$.

A uniform estimate already follows in one range. [Choose $N^{k+1}$](AbcDirectRange.lean) before choosing a pair or degree. For every positive $N$ and every $d\ge k+1$ with $U_d\le Nr$,

$$ z^k\le N^{k+1}s_d^{k+1}.$$

Indeed $rz\le s_d c U_d\le Ns_d cr$ and $c^{k+1}\le c^d=z$. [Cancellation and powers](AbcDirectLight.lean) give the result. This estimates the powered sum. There is no asserted uniform cap on $U_d$. Already at $d=2$, [taking $a=1$, $c=3^{j+1}-1$](AbcDirectExample.lean) gives $U_2=3^j>j$ for every count $j$.

## One reading across prime degrees

For a prime degree $d$ missing $b$, [the gap quotient](AbcDirectFresh.lean) is coprime to $abc$. Thus $s_d=r\operatorname{rad}(q_d)$ and $U_d=R(q_d)$. [The power comparison](AbcDirectReading.lean) gives for each prime $p$ and every $j>0$

$$p^j\mid U_d\quad\Longleftrightarrow\quad
p\nmid abc,\quad a^d\equiv c^d\pmod p,\quad
a^{p-1}\equiv c^{p-1}\pmod {p^{j+1}}.$$

At such a prime the distinct endpoint residues imply $d\mid p-1$. Raising to $(p-1)/d$ preserves multiplicity because the latter count misses $p$. Removing the radical shifts the test up exactly one power. Every divisor of $q_d$ is one modulo $d$. This calculation makes no assumption about simultaneous return of the endpoints at the small moduli.

For a cutoff $H$, take all prime $d\le H$ missing $b$. A prime common to two distinct quotients would give equality of the endpoints after both powers. [Coprimality of the two degrees](AbcDirectApart.lean) would give equality already at degree one, contradicting the exclusion of primes of $b$. Thus the [simultaneous factor](AbcDirectUnion.lean) $T$ is the product of the $U_d$, with value one for an empty selection. It is constructed by induction on the cutoff, retaining the old factor when the next degree fails the tests. Its universal divisibility property makes it the least common multiple up to rows.

There are two independent ways to fix the same $T$.

1. Each positive prime power dividing $T$ is supplied in full by one of the selected $U_d$. A partial contribution from each of several degrees cannot supply it.
2. In the residue display, keep the test at $p-1$ and allow any one selected degree for the test modulo $p$. This [definition](AbcDirectProbe.lean) uses the starting endpoints and $abc$. It does not use $q_d$, $U_d$ or the powered radical.

[The two readings agree](AbcDirectCommon.lean) and each fixes a unique positive row. The same $T$ divides $U_D$ for every positive common multiple $D$ of the selected degrees. This uses composition and the least common multiple property together.

## Transferring the uniform estimate

[The first equivalent question](AbcDirectTest.lean) uses $T$ for any fixed cutoff $H$. With $l=k+1$, require $(cT)^l\le r^l c$ only when $cT>Nr$, with $N$ fixed before the pair.

For the forward direction choose a positive common multiple $D$ of all positive degrees through $H$. Set $L=2l$ and $j+1=LD$. Given ordinary abc, take its coefficient $I$ at index $2j+1$. The [unit estimate](AbcFoldSlack.lean) at index $j$ holds at height $z=c^D>I$. In particular it holds whenever $c>F=I+D^L$. Then $s_D(cU_D)\le Drz$ and $z^j\le s_D^{j+1}$ give

$$ (cU_D)^{LD}\le (Dr)^{LD}z,\qquad (cU_D)^L\le (Dr)^L c .$$

[Strict growth of powers](AbcDirectRoot.lean) justifies the second step. [Squaring and comparing](AbcDirectAbsorb.lean) with $D^L<c$ yields $(cU_D)^l\le r^l c$. It passes to $T$ by divisibility. For $c\le F$, use $T\mid U_D\mid q_D\mid y$ to get $cT\le F F^D$. Taking $N=F F^D$ [covers all heights](AbcDirectThreshold.lean).

Conversely, $cT\le Nr$ gives $c\le Nr$. Above $N^l$ this implies $c^k\le r^l$. In the remaining range use $c\le cT$ and the proposed estimate. [The threshold proof](AbcDirectReturn.lean) and the [ordinary tail argument](AbcTail.lean) cover all smaller heights with one coefficient.

## Why the restricted squares suffice

At cutoff two with $b$ odd, $T=U_2$ and the quotient is $q=a+c$. Compare the radicals of two sums on the same endpoints,

$$a+b=c,\qquad a+c=q,\qquad r=\operatorname{rad}(abc),\qquad s=\operatorname{rad}(acq).$$

The radical $S$ of the squared sum $a^2+bq=c^2$ has [two exact readings](AbcDirectMirror.lean),

$$S=r\operatorname{rad}(q)=s\operatorname{rad}(b),\qquad
r q=S U\le s(cU).$$

Start from any [power trial](AbcFoldTrial.lean) at degree two with height $q$ and full radical $s$. One summand and $q$ have roots returning to one through $H$. Every prime through $H$ divides the other summand, so misses $q$. In particular $q$ is odd. [Order the summands](AbcDirectOrder.lean) as $a<c$ and put $b=c-a$. Then $b$ is odd, $a,b$ are coprime, and the quotient of the difference of squares is exactly $q$. Since $q$ is a square, its radical divides its root. [Cancellation](AbcDirectSquare.lean) gives $q\mid U^2$.

If $q\le Ns$, the [low range](AbcDirectLow.lean) gives $q^k\le N^l s^l$. Otherwise $\operatorname{rad}(q)\mid s$ forces $U>N$ and $r q\le s(cU)$ forces $cU>Nr$. Thus [the same sum passes every restriction](AbcDirectRare.lean). The open estimate would then give
$$ (rq)^l\le s^l(cU)^l\le s^l r^l c\le s^l r^l q,$$
hence $q^k\le s^l$. The coefficient $N^l$ works on both ranges. [Removing the fixed small-prime product](AbcDirectRestricted.lean) gives the earlier trial estimate, which [transfers to every starting pair](AbcFoldReturn.lean).

## Why the restricted cases occur

For any $H\ge2$ and any proposed $N$, take a prime $p>H$, put $F=2pN$ and $R=2^F\ge F$. Choose a [common return](AbcDirectPeriod.lean) $t>0$ through $H+R$. The prime $p$ is coprime to $R$ and separately to each positive modulus through $H$. Thus $v=p^t$ returns to one at all those moduli. Put $q=v^2$ and $j=q-1=Ru$. The only possible prime of $R$ is two and the only prime of $q$ is $p$. The radical $s$ of $1+j=q$ divides $2pu$, so [the high condition holds](AbcDirectTall.lean),

$$ Ns\le 2pNu\le Ru=j<q.$$

The ordering argument therefore supplies a case for every $H,N$, even with the selected square summand equal to one. This construction rules out eliminating all high cases by enlarging $N$. It does not violate the proposed estimate.

## Proof boundary

All arithmetic in these formulas abbreviates relations on recovered counts. [The public proof](AbcReturn.lean) obtains the result before applying the recording rule for each allowed unit. [The closed example](AbcModel.lean) uses the inherited realization. [The dependency report](FOUNDATIONS.md) tracks the remaining host rules. The [verification record](README.md#verification) distinguishes the general proof from that model. No analytic estimate or external result enters the construction.
