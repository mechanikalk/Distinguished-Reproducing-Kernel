# What the signed totals must cancel

**[The general internal BSD equality](../bsd-general/BUClaim.lean#L26) remains open.** The new proof gives a lower bound on the sum of the absolute entries at every depth. If a signed row fades, there is enough cancellation to find a negative entry at a power of a prime outside any prescribed finite set, at the depth under test. For that row the search for independent directions can be confined to primes with such a negative entry.

The general theorem [bmd_return](BMdReturn.lean#L59) takes the unchanged input of [polar_select](../polarization/RHPolarSelection.lean#L46). Its [conclusion](BMdReturn.lean#L22) retains [the earlier result](../bsd-paired-powers/BPyReturn.lean) and proves the following claims. Its proof uses the marked solution obtained from the return condition. It constructs the result before applying the recording rule. [bmd_model](BMdModel.lean#L21) gives a closed instance.

## Which choices matter

Fix a nonsingular short equation, its mask $h$, and a depth $i$. Write $F$ for [BUCoeff](../bsd-general/BULocal.lean) and $G=D^iF$ for the actual divisor reading, with $DG(n)=\sum_{d\mid n}G(d)$. The notation here describes the internal arithmetic. The proof never requests a new arithmetic structure or a change to the equation.

* [bu_mask](../bsd-general/BUMask.lean) fixes the mask up to equality of rows. [bo_replace](../bsd-order/BOThin.lean) transports fading to the representative supplied by the selection. [bcl_forced](../bsd-cancellation/BClForced.lean) fixes the absolute total, magnitude of the signed total and their difference across the permitted representatives.
* A set of excluded primes is represented by a positive count $b$. Restricting a row sets its entries to zero on indices sharing a prime with $b$. [bsl_layer](../bsd-slices/BSlLayer.lean) proves that this preserves fading. The original row stays in the conclusion. There is no requirement to find a particularly favorable exclusion.
* The cutoff, multipliers, common multiple and finite witnesses need not be unique. The proof constructs suitable multipliers before the depth is chosen. The first-scan witnesses may depend on the layer and on the requested lower endpoint.

## The forced growth

For any depth bound $E$ and any exclusion $b$, [bmd_common](BMdUniform.lean) supplies positive counts $k,t$ that work for **every** $i\le E$, both on $G$ and on its restriction. For either row $R$, write

$$
P_R(n)=\sum_{a\le n}|R(a)|,\quad
T_R(m)=\sum_{a\le m}(m+1-a)R(a),\quad
A_R(m)=T_{|R|}(m),\quad C_R(m)=A_R(m)-|T_R(m)|.
$$

1. [bmd_peaks](BMdPeaks.lean) gives arbitrarily late $n$ with $n\le kP_R(n)$. It also rules out both the first-scan smallness test and the double-scan fading test on $|R|$. These facts use no fading assumption on $G$.
2. [bmd_double](BMdDouble.lean) gives $m^2\le 4k A_R(m)$ at $m=2n$. The last $n$ summands of the double scan each contain the same prefix.
3. If $G$ fades, use the test at $t=8k$ and take a witness late enough. Then $8k|T_R(m)|\le m^2\le 4k A_R(m)$. Since $A_R=|T_R|+C_R$, [bmd_pay](BMdPay.lean) gives both $m^2\le tC_R(m)$ and $A_R(m)\le 2C_R(m)$ at that same endpoint, arbitrarily late.
4. [bmd_band](BMdBand.lean) gives both kinds of loss bound with fixed positive multipliers **without assuming fading** whenever [BPyBand](../bsd-paired-powers/BPyBand.lean) holds. For $A=0$ or $B=0$, [bpy_select](../bsd-paired-powers/BPySelect.lean) constructs such a prime for any depth bound at least two. The sign reversal there uses a zero of $F$ at the prime. The mass argument below handles a zero of $G$ even if $F$ was nonzero.

## Why the lower bound survives the passes

At a retained prime $p$ the first entry is $G(p)=F(p)+i$. The old [paired-column identity](../bsd-paired-powers/BPyBalance.lean) at exponent zero gives

$$
G(p^2)+p=F(p)G(p)+G(2^2).
$$

Here $2$ divides the original mask, and the [omitted-column recurrence](../bsd-paired-powers/BPyColumn.lean) gives $0\le G(2^2)\le i^2$. Put $H=i^2$, $D=H+1$, $L=2D$. For $p>L$, if $G(p)$ vanishes then $|G(p^2)|\ge p-H$. Otherwise $|G(p)|\ge1$. [bmd_prime](BMdPrime.lean) therefore supplies $d=p$ or $p^2$ with $p^2 |G(d)|\ge d(p-H)$. This is where the second power matters.

Take $j\ge L$ and a positive $s$ divisible by $h$ and by each prime through $j$. With the same clearing $r$ through $x^2$, write

$$
U_s(x)=\sum_{\substack{a\le x\\(a,s)=1}}\frac{r}{a}, \qquad
V_s(x)=\sum_{\substack{a\le x^2\\(a,s)=1}}\frac{r}{a}|G(a)|.
$$

[BMdAt](BMdBase.lean) states $jU_s(x)\le (j+L)V_s(x)$. [bmd_down](BMdDown.lean) proves this by finite descent. If $x\le j$, only the unit can contribute on the left. [bmd_skip](BMdSkip.lean) handles a composite successor or one already excluded. In the remaining case write $p=j+1$, $g=ps$, $y=\lfloor x/p\rfloor$.

* [bmd_ones](BMdOnes.lean) splits the unit sum exactly as $pU_s(x)=pU_g(x)+U_s(y)$. The last term includes all further powers of $p$. It also gives $pU_s(y)\le pU_g(y)+U_s(y)$.
* [bmd_slice](BMdSlice.lean) keeps every surviving term for $g$ and adds the disjoint terms at $da$ with $(a,g)=1$ and $a\le y^2$. Multiplicativity of the same row gives $p^2 V_s(x)\ge p^2 V_g(x)+(p-H)V_g(y)$.
* Eliminating $U_s(y)$ gives $(p^2-D)U_s(x)\le p^2 U_g(x)+(p-H)U_g(y)$. [bmd_algebra](BMdAlgebra.lean) combines the two comparisons at $g$ with $Lp\ge D(j+L)$ to finish [the prime step](BMdStep.lean).

At $j=L$ this yields $U_s(x)\le 2V_s(x)$. [bmd_family](BMdFamily.lean) chooses one $s$ covering $h,b$ and the primes through $2(E^2+1)$. In [bmd_cover](BMdCover.lean), the surviving positions $sa+1$ supply the lower comparison. The enlarged clearing on the right pays for the factor two. The comparison applies to the original row and its restriction because they agree on indices coprime to $s$. [bcl_witness](../bsd-cancellation/BClWitness.lean) converts the comparison to actual first-scan witnesses.

For a finite check, on $y^2=x^3-x+1$ at depth two, $F(19)=-2$, $G(19)=0$, and $G(361)=-16$. The [diagnostic](readings.py) also visits a depth-three zero and checks repeated factors. Its [output](../verification/bsd-depth-mass/readings.txt) supplies no proof data.

## Which conjunction tests independence

The earlier [bpy_active](../bsd-paired-powers/BPyTail.lean) excludes eventual nonnegativity of all prime-power columns when $G$ fades. The new [bmd_negative](BMdNegative.lean) produces a witness. Given any finite exclusion and any test proved outside a finite set, it supplies a retained prime $p$ satisfying that test, a positive exponent $a$, and $G(p^a)<0$. The proof joins all exceptions first. Positive cancellation on the restricted row forces a negative summand in that finite prefix. [bmd_extract_bound](BMdExtract.lean) uses the existing factorization to find a negative entry at a prime power in the same prefix. No sign, prime distribution or rank hypothesis is added to the input of the general theorem.

There is a hidden dependence in using the entire [grid test](../bsd-grids/BGdTest.lean) to recognize independence. Its [path](../bsd-grids/BGdPath.lean) already requires BUFree. The joint theorem [bpy_joint](../bsd-paired-powers/BPyJoint.lean) is useful for a **prescribed** selection. In that situation its eventual tests, including the two cells determining the equation, can all be retained by bmd_negative. Demanding the grid path to establish the selection would assume part of what we need.

[BMdRun](BMdRank.lean#L22) fixes one final span, one set of marks and one reading **before** quantifying over exclusions. Each exclusion must leave a negative prime-power column at a prime that also passes [BPySteps](../bsd-paired-powers/BPySteps.lean). Each insertion uses the preceding span, marks and divisor reading. This keeps the reciprocal tests over the nested spans as well as the two changes at the prime. The reciprocal tests have their own prime quantifiers.

* [bmd_chain](BMdRank.lean#L30) derives independence from a run, with no smallness hypothesis.
* [bmd_rank](BMdRank.lean#L40) shows that **given fading**, independence is equivalent to such a run. Its forward proof starts with a chain. Fading supplies a prime where a power has negative value and the simultaneous tests hold. The proof does not obtain the chain from the sign.
* The [dependency review](../verification/bsd-depth-mass/review.txt) checks the definition separately from both proofs. The definition uses neither rank nor fading predicates. The proof of the equivalence uses both. A regression test inserts the entire grid test and checks that the resulting dependence on BUFree is rejected.

### A check on the same cubic

[The earlier pair](../bsd-cancellation/BClPair.lean) on $y^2=x^3+8$ has a free point and a point failing the first freedom test. At $p=11$ the first divisor reading has $G(11)=1$ and $G(121)=-10$. The signed total through 121 is $-533$, its unsigned counterpart is $17709$, and their loss is $17176$ for either proposed choice. The [finite calculation](readings.py) gives the following grid readings.

| Point | Cell modulo 11 | Removed position | Remaining count | Remaining sum of positions |
|---|---|---:|---:|---:|
| $(-7/4,13/8)$ | $(1,3)$ | 35 | 10 | 634 |
| $(-2,0)$ | $(9,0)$ | 10 | 10 | 659 |

The counts and the negative entry agree. The positions distinguish the choices. The freedom verdicts come from the previous Lean proof. A failed proposal on a curve that also has a successful one cannot refute an existence claim.

## The open implication

All ten theorem types directly mentioning BUBSD in the [review](../verification/bsd-depth-mass/review.txt) have it on one side of an equivalence. [bu_step](../bsd-general/BUClaim.lean#L37) isolates the initial signed estimate and the two directions at a successor. At depth zero an empty chain is available. The estimate $M|T_F(m)|\le m^2$ for every fixed positive $M$ at **all sufficiently late** $m$ remains to be proved. At a successor we need the same signed estimate for the next layer exactly when some preceding chain admits an independent extension.

The lower bounds above hold at arbitrarily late endpoints. They control $C_G$ and $A_G$. Fading asks for an upper bound on **their difference** at every sufficiently late endpoint. Neither a negative entry nor a large cancellation at one endpoint establishes that bound. Conversely, the open direction from fading to a run needs the nested-span witnesses. An actual counterexample would require a single nonsingular equation and a depth where exactly one side of the original equivalence holds.

## Reproducing the checks

Run these commands in the parent directory. Use the shared guard for every Lean run.

~~~sh
python3 -B bsd-depth-mass/check_depth_mass.py --build
python3 -B bsd-depth-mass/replay_checked.py
python3 -B bsd-depth-mass/check_depth_mass.py --inventory
python3 -B bsd-depth-mass/test_depth_mass.py -v
python3 -B bsd-depth-mass/readings.py
python3 -B bsd-depth-mass/review_depth_mass.py
~~~

The package imports the existing BPyReturn branch and local helpers. The optional Python examples are independent of the proof. The general proof uses Lean types, binding, quantifiers, logical rules, reduction and kernel checking. The closed model additionally uses the previous field construction indexed by Lean natural numbers. The pinned source archive, preparation patch, compiler and compiled cache are needed to repeat this check. The checker option `--replay` recompiles before replay.

The [guarded build](../verification/bsd-depth-mass/build.txt) used the 9,536 MiB shared limit. Its log collects incremental checks for the 31 final files, omitting superseded attempts. The guard stopped BMdPay after object write. The checker discarded that output and the guarded retry succeeded. The log contains both reports for its two declarations. All 48 distinct declarations reported no axiom dependencies. The [fresh replay](../verification/bsd-depth-mass/replay.txt) verified 1,835 compiled modules against the sources, imports, compiler, flags, preparation patch and object hashes. It checked the three binder domains against polar_select, replayed 10,873 declarations in an empty kernel, checked 8,597 theorem statements and rejected a corrupted bmd_return proof.

The [inventory](../verification/bsd-depth-mass/summary.json) compares the pinned inherited proofs and declarations, excluding the preceding entry and model wrappers. The general proof uses 7,621 declarations, including 6,156 theorems, without Nat or the field model. Its inherited foundation contains 82 host declarations, 14 project primitives and 13 generated recursors. The [18 package tests](../verification/bsd-depth-mass/tests.txt) include the inventory comparison and negative controls. The [datum and thermodynamics checks](../verification/bsd-depth-mass/audit.txt) include 7 datum tests and 134 thermodynamics tests. The three locked sources match commit `4fe8bb34e`.
