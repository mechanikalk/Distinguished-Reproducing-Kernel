# What the same prime forces about independent directions and signed totals

**The [internal rank equality](../bsd-general/BUClaim.lean#L20) remains open.** The new result identifies the exact logical content of one restrictive conjunction. On a fixed equation, adjoining the sign and cancellation tests through every finite depth to the full face condition costs exactly one condition on the original coefficient row. That condition has no depth parameter. It is already implied by one eventual quadratic bound at *any* depth.

Start at [byu_meet](BYuMeet.lean#L45) for the equivalence, [byu_supply](BYuRank.lean#L22) for the consequence of assuming a bound and [BYuRank](BYuRank.lean#L51) for their conjunction. [byu_direct](BYuDirect.lean#L35) and [byu_return](BYuReturn.lean#L24) use the exact input of [polar_select](../polarization/RHPolarSelection.lean#L46). [byu_model](BYuModel.lean#L21) gives a closed instance.

## Which choices were already fixed?

The two return conditions and a positive entry yield the tables used by the whole proof. The short equation and the two rank tests specify the question. There is no theorem here that the datum singles out that question among all possible observations.

* The two readings start from the same [cubic difference](../bsd-general/BUGrid.lean#L18), $x^3+Ax+B-y^2$. The [point test](../bsd-general/BULine.lean) asks whether this is blank. The grid counts the cells where the squared difference is divisible by a prime.
* For fixed $A,B$ the [mask](../bsd-general/BUMask.lean#L25) is unique up to row agreement. The [coefficient law](../bsd-general/BUData.lean#L45) fixes $F=\mathrm{BUCoeff}(A,B,h)$. For a retained prime, $F(p)=p-c_p$, where $c_p$ is the affine count.
* Write $G_i$ for the result of $i$ divisor passes on $F$. The signed total is $T_i(n)=\sum_{a=1}^n(n+1-a)G_i(a)$. [bu_reading](../bsd-general/BUReading.lean#L20) gives $G_i(p)=F(p)+i$ at retained primes. It proves that agreement of the totals at every positive endpoint is equivalent to agreement of depths. [bo_replace](../bsd-order/BOThin.lean#L50) allows any representative of the actual layer in the fading test.
* The [line closure](../bsd-general/BUSpan.lean#L19) is determined by all closed families containing the old family and the new position. A [free choice](../bsd-general/BUSpan.lean#L41) requires a further strict decrease for every new challenger. [bu_fixed](../bsd-general/BUChain.lean#L72) preserves the depth through arbitrarily many strict replacements of the last generator.

There is a concrete loss of information when a grid is replaced by its count. The separate [BMkResult](../bsd-remainders/marks/BMkReturn.lean#L21) proves that on $y^2=x^3+5x$, $(0,0)$ is dependent and $(1/4,9/8)$ is free over the empty family. At $p=7$ these reduce to cells 1 and 17 in the numbering $1+x+py$. The seven affine cells have index sum 128.

| Mark removed | Remaining count | Remaining sum of indices | First divisor reading at 7 |
| --- | ---: | ---: | ---: |
| $(0,0)$ | 6 | 127 | 1 |
| $(1/4,9/8)$ | 6 | 111 | 1 |

This compares marks on one curve. It gives no counterexample to the rank equality. The [finite test](test_window_examples.py) also evaluates the two removals at 13 and 17. The freedom judgements come from the separate branch, whose [saved evidence tests](../verification/bsd-signed-window/marks.txt) were run separately. That branch is outside this kernel replay.

## The conjunction and its hidden requirement

Fix $j=i+1$. [BYuMeet](BYuMeet.lean#L23) fixes relations $R,S$ representing two grids and a reading $G_i$ before any depth limit $E$ or finite exclusion $t$. The definition imposes the face tests on these relations. The construction from an independent chain uses actual cubes. For each $E,t$ one prime outside the exclusion must satisfy all the following. That prime may depend on both $E$ and $t$.

1. [BQtFace](../bsd-prime-positions/BQtFace.lean#L23) reads $2^i$ new cells. Both corrected traces give the same original coefficient. **Every representative in $S$ of a new occupied cell must also be free and give a valid pick at depth $j$.** Its span must match the specified extension. [BPyStep](../bsd-paired-powers/BPyStep.lean#L22) says that inserting this representative in the generator list removes its index from the position sum, lowers the remaining count by one and raises the signed second difference at $p$ by one. The $2^i$ positions of the new face represent alternative choices of this single step.
2. [BYuHit](BYuJoint.lean#L24) uses that same prime for the affine count, a negative value $F(p^a)$ and the [pair of consecutive powers](../bsd-sign-return/BLjPair.lean#L25) containing the first negative second differences through $E$. It also includes [BYqBoth](../bsd-square-mass/BYqDirect.lean#L22), a quadratic lower bound on cancellation at every sufficiently late endpoint of $F$.
3. For each layer through $E$, the smaller sign contributes a fixed fraction of the absolute mass on arbitrarily late intervals of any prescribed multiplicative length. The constants may depend on the layer and length. The different layers need not use the same interval.

Write $S(F)$ for [BXqSupply](../bsd-column-test/BXqSpan.lean). For every finite set of excluded primes, some remaining prime $p$ has $F(p^a)<0$ at a positive exponent $a$. Lean proves

$$
\mathrm{BYuMeet}(i,j)\quad\longleftrightarrow\quad
\mathrm{BUIndependent}(j)\ \land\ S(F).
$$

[byu_extract](BYuMeet.lean#L32) uses positivity of the face count only to locate an occupied cell. It then uses the pick supplied **inside** the face condition to obtain a chain. For the reverse direction, take a genuine extension, keep its two grids fixed and combine their finite exceptions with those of the sign test before applying $S(F)$. Thus the existential witnesses cannot be chosen at unrelated primes. The cutoff $N$ in this equivalence is existential. The finite calculation below fixes $N$ in advance.

## What one finite interval forces

[BYuCore](BYuDirect.lean#L22) gives positive constants $\alpha,\beta$ after the equation and positive exclusion $t$ are fixed. The same constants work for **every** depth $i$, nonnegative multiplier $k$ and positive $x\ge(\beta k+1)^2$. Put $m=\alpha x$. [BYuChoice](BYuChoice.lean#L25) proves at least one of

* some $x\le n\le m$ has $|T_i(n)|> k n^2$,
* some $p\nmid ht$ has $F(p^a)<0$ with $a>0$ and $p^a\le m^2$.

Both may occur. The proof searches the finite interval constructively. It uses no estimate on the distribution of primes.

1. [byu_filter](BYuFilter.lean#L55) transfers a square bound across removal of a new prime $p$. The lower endpoint is multiplied by $(3p)^2$ and the bound by 3. [byu_finite](BYuTransfer.lean#L72) iterates this to obtain multipliers $c,d$ for the enlarged mask $g=th$. A repeated or already omitted prime needs no further enlargement in this transfer. The original rank test still uses $h$.
2. Write $F_g$ for the original coefficient law with this temporary mask. At a retained prime and $D=p^a$, [byu_ladder](BYuLower.lean#L22) gives
   $F_g(p^2Dn)+pF_g(D)F_g(n)=F_g(pD)F_g(pn)$, including when $p\mid n$.
   Applying this with $n=D$ and multiplying over full prime powers proves [byu_square](BYuLower.lean#L74). Nonnegativity through $m^2$ forces $F_g(u)^2\ge u$ for $u\le m$ coprime to $g$.
3. Put $s=g+1$, $y=cx$, $K=dk$, $\ell=8sK+1$, $n=2sy$, $m=2n$. These give $\alpha=4sc$ and $\beta=8sd$. The $y$ positions $g(y+r)+1$, $1\le r\le y$, each contribute at least $\ell$. Every divisor pass [retains these lower bounds](BYuLower.lean#L238) on a nonnegative prefix. The second scan yields at least $n\ell y$. The [exact excess](BYuCost.lean#L22) over $Km^2$ is $ny>0$.
4. Consequently a bounded interval forces a negative entry through $m^2$. [byu_locate](BYuLocate.lean#L19) takes a full prime power dividing that entry and recovers its negative sign on the original $F$.

One eventual bound $|T_s(n)|\le k n^2$ gives such an interval for every exclusion at that same depth $s$. This proves $S(F)$. In particular under that bound the whole face and sign test reduces to independence for **every** successor $j$, even if $j\ne s$.

For the further cancellation assertion let $A_i=T_{|G_i|}$ and $C_i=A_i-|T_i|$. This loss equals twice the smaller of the positive and negative weighted sums. [byu_loss_mono](BYuInterval.lean#L39) proves monotonicity even when the smaller sign switches. [byu_interval](BYuInterval.lean#L65) shows that a negative value $G_i(p^a)$ gives, for each fixed $L\ge1$, constants $u,v>0$ and arbitrarily late $[r,Lr]$ throughout which $n^2\le uC_i(n)$ and $A_i(n)\le vC_i(n)$. Given any free step, [byu_face](BYuFace.lean#L44) keeps both actual cubes, takes $E=j$ and allows any further cofinite prime restriction. Successor independence supplies such a step. An admissible bounded interval then gives the joint prime witness.

## What would finish the proof?

[bu_universal](../bsd-general/BUGeneral.lean#L51) reduces the unchanged question to [BUStep](../bsd-general/BUClaim.lean#L32) on every nonsingular equation. The two missing assertions are

* $T_0(n)=o(n^2)$,
* for every $i$, $T_{i+1}(n)=o(n^2)$ if and only if some chain at depth $i$ admits the strict enlargement in [BUAdvance](../bsd-general/BUChain.lean#L30).

The bound needed here is $m|T_i(n)|\le n^2$ for every positive multiplier $m$ at all sufficiently large $n$. A fixed fraction of cancellation on arbitrarily late intervals does not give this estimate. Nor does uniqueness of the exact row decide its growth.

The existing [bmv_meet](../bsd-moving-prime/BMvMeet.lean#L33) yields the conjunction of independence and fading when its joint hypothesis is supplied. [bzk_rank](../bsd-finite-span/BZkRank.lean#L57) also retains both requirements. The [empty family comparison](../bsd-grid-response/BYpJoint.lean#L51) uses a single response. [byp_rank](../bsd-grid-response/BYpSpan.lean#L59) characterizes whether a chain of any given length exists using one layer. It looks at arbitrarily late endpoints and then varies the prime. [byp_fades](../bsd-grid-response/BYpQuiet.lean#L58) asks for eventual absence of hits at each fixed prime outside a finite set. These quantifiers are different. The [review](../verification/bsd-signed-window/review.txt) checks direct references, their surrounding conditions and several nested definitions. All 25 declarations referring directly to the universal target in a statement or definition place it in an equivalence. The 30 references to the eight named reductions inspected by the script also occur inside equivalences with the universal or individual claim. A search of statements cannot rule out a further argument from their conjunction.

## Reproduction

Run from the project root using the existing shared guard.

~~~sh
python3 -B bsd-signed-window/check_signed_window.py --build
python3 -B bsd-signed-window/replay_checked.py
python3 -B bsd-signed-window/check_signed_window.py --inventory
python3 -B bsd-signed-window/review_signed_window.py
python3 -B bsd-signed-window/test_signed_window.py -v
~~~

The replay checks compiler, flags, patched source, imports and object hashes before starting a new kernel driver. It compares the actual input domains of both public theorems with the original datum. The [upstream checks](../verification/bsd-signed-window/upstream.txt) cover the datum lock, thermodynamics and preceding package. The [finite examples](../verification/bsd-signed-window/examples.txt) are separate from the proof.


The [guarded build](../verification/bsd-signed-window/build.txt) and [fresh replay](../verification/bsd-signed-window/replay.txt) cover 3,040 compiled modules. The package contributes 30 theorems and 14 definitions. The direct proof uses 3,655 declarations including 3,026 theorems. The combined proof uses 9,982 declarations including 8,011 theorems, with no Lean natural numbers or concrete field model. Adding the closed model gives 13,234 declarations and 10,452 checked theorem statements. The kernel rejected a deliberately damaged proof.

The [inventory](../verification/bsd-signed-window/summary.json) records 82 inherited host declarations, 14 project primitives and 13 generated recursors in the general proof. Types, predicate quantification, reduction and kernel checking still rely on Lean. The general theorem uses no new mathematical axioms. Its proof of interval cancellation uses the peaks in [bmd_uniform](../bsd-depth-mass/BMdUniform.lean#L26). That supplier also proves failure of thinness for the *absolute* mass. This accounts for the reference to `BOThin` in the proof graph. It supplies no signed fading premise.

The [workspace search](../verification/bsd-signed-window/search.txt) covers literal names in Lean sources under this project. The [statement review](../verification/bsd-signed-window/review.txt#L11) separates proof dependencies from the definitions expanded by the two rank tests. Within the RH namespace their shared definition is `BUError`. The tests also share the underlying datum, arithmetic and logic outside that namespace.

The [saved inventory check](../verification/bsd-signed-window/inventory.txt) agreed with the replay. All [19 package tests](../verification/bsd-signed-window/tests.txt) passed, including six finite calculations and checks that reject changes to the premise list, prime, depth, interval or dependency graph.
