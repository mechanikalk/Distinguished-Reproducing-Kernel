# What the same primes force at every earlier depth

**The general internal [BSD equality](../bsd-general/BUClaim.lean#L26) remains open.** The new results connect the signed totals to the curve equation on the same prime columns. They also show exactly where the existing independence argument uses an extra fact about a proposed point.

Start at [bws_return](BWsReturn.lean#L90) for the original input and [BWsResult](BWsReturn.lean#L23) for the full statement. The proof reuses [the preceding result](../bsd-depth-mass/BMdReturn.lean) and the unchanged [polar_select](../polarization/RHPolarSelection.lean#L46). It proves the conclusion before recording it. [bws_model](BWsModel.lean) supplies the closed witness.

Fix a nonsingular short equation, its original mask $h$ and $F=$ [BUCoeff](../bsd-general/BULocal.lean). Write $G_j=D^jF$ with $DG(m)=\sum_{a\mid m}G(a)$, and $T_G(n)=\sum_{a\le n}(n+1-a)G(a)$. [Fading](../bsd-order/BOThin.lean#L20) at $i$ means that for every positive count $M$ we eventually have $M|T_{G_i}(n)|\le n^2$ at every endpoint. These are readings chosen in the existing goal. The equation and depth are universally quantified. The proof adds no lattice, growth law or prescribed independent point to the datum.

## One curve test for all bounded errors

For a rational pair $(x,y)$ let $z=x^3+Ax+B-y^2$. [bu_clear](../bsd-general/BUProbe.lean#L49) supplies $d>0$ with $u=dz$ integral. A passing [probe](../bsd-general/BUProbe.lean#L20) at $p\nmid d$ requires $p\mid u^2$.

* [bws_probe](BWsWindow.lean#L21) fixes a bound $b$ and any prime avoiding the positive counts through $b$. For **every** pair with $d\le b$ and $u^2\le b$, passing the probe is equivalent to lying on the curve. A positive $u^2$ in this range cannot be divisible by that prime. This finite fact needs neither rank nor fading.
* [bws_window](BWsWindow.lean#L46) assumes that the signed reading at $i$ fades. After any prescribed finite exclusion it supplies one further exclusion, fixed before considering any pair, on which this equivalence holds. Negative weight is still unbounded on the remaining primes, simultaneously through depth $i$ in the sense below.
* [bws_detect](BWsDetect.lean#L21) keeps the same rational pair while varying the primes. Under that same fading hypothesis, it is a point exactly when **after every finite exclusion** there exists a retained prime at which it passes and each depth through $i$ has a negative entry on a positive power of that prime. The exponents may differ. For the reverse implication use $b=d+u^2$. One passing prime beyond the resulting exclusion suffices.

For example, $(3,4)$ gives $z=19$ on the test $y^2=x^3+8$. It passes at 19. It fails at $367>19^2$. The two columns have $(G_0(p),G_1(p))=(-8,-7)$ and $(-4,-3)$ respectively. This [finite calculation](../verification/bsd-depth-signs/readings.txt) illustrates the distinction between one passing column and a fixed candidate that keeps passing. It makes no assumption or inference about fading.

## Which weight is shared

For a positive count $t$, omit its prime divisors. At endpoint $n$ read the negative weight

$$
V_j(t,n)=\sum_{\substack{p^a\le n,\ a>0\\p\nmid t}}
           \frac{\max(-G_j(p^a),0)}{p^a}.
$$

This notation abbreviates the existing [charge](../bsd-tail/BACharge.lean) on the prime-power restriction. Lean uses a common positive multiple of the indices to clear every denominator. The inequalities hold for every allowed clearing.

1. [bws_tail](BWsTail.lean) proves that if $G_i$ fades, then for every $t$ the weight $V_i(t,n)$ eventually exceeds each prescribed bound. After every positive start an interval adds at least $1/2$. This tests the **same depth**. It does not require fading of another divisor pass.
2. [bws_keep](BWsKeep.lean) chooses a multiple $u$ of $t$ retaining precisely those surviving primes through $n$ that already contribute negative weight to $V_i(t,n)$. This fixes the restriction on the observed primes even if several counts represent it.
3. [bws_across](BWsAcross.lean#L53) is unconditional in rank and fading. For $j+r=i$, $0<k$ with $r\le k$, and every surviving prime at least $k$, it proves
   $$(k-r)V_i(t,n)\ \le\ k V_j(u,n).$$
   The right side uses **only** the terminal contributors at this same endpoint. A previous layer may contribute at another power of the same prime.
4. In [bws_together](BWsTogether.lean#L36), take $k=i+1$ after excluding the smaller primes. Then $k-r=j+1$. To force weight at least $s$ at every earlier depth it suffices to reach $ks$ at depth $i$. There is one threshold for all $j\le i$. For each later endpoint the proof chooses one $u$ before the depth, the representative of the earlier reading and the clearing. The surviving set can grow with the endpoint.

The finite comparison follows from $G_{j+1}(p^a)=G_j(p^a)+G_{j+1}(p^{a-1})$. At $a=1$ the extra term is the unit and cannot increase negative weight. At larger exponents [bws_map](BWsMap.lean) bounds any increase by the preceding negative weight divided by $p$. Distinct powers with positive predecessors use distinct predecessors. [bws_pack](BWsPack.lean) sums without counting one predecessor twice. [bws_step](BWsStep.lean) gives $(k-1)V_{j+1}\le kV_j$ for a fixed restriction. [bws_pass](BWsPass.lean) iterates the estimate, and [bws_filter](BWsAcross.lean#L23) shows that changing $t$ to $u$ leaves the terminal charge unchanged.

## Why negative weight must grow at the tested depth

Write $R$ for $G_i$ restricted to indices coprime to $t$, and use

$$
H_n=\sum_{a\le n}1/a,\quad S_n=\sum_{a\le n}R(a)/a,\quad
W_n=\sum_{a\le n}|R(a)|/a,\quad A_n=\sum_{j\le n} S_j.
$$

* Let $U_n$ be the positive part summed with the same denominators. [bnp_balance](../bsd-prime-signs/BNpBalance.lean) gives $U_n-S_n\le U_n V_i(t,n)$. Thus if $V_i(t,n)<1/2$, then $S_n\ge U_n/2$. [bws_prefix](BWsPrefix.lean) uses $W_n+S_n=2U_n$ to get $W_n\le4S_n$ and $S_n\ge0$.
* [bmd_family](../bsd-depth-mass/BMdFamily.lean) supplies a fixed positive $s$ with $H_x\le sW_m$ at $m=(sx)^2$. Unless some prefix already contributes half a unit, [bws_lower](BWsLower.lean) gives $mH_x\le4sA_{2m}$ by retaining at least $m$ terms of the sum.
* [bsl_layer](../bsd-slices/BSlLayer.lean) transfers the given fading to $R$. [bcn_mean](../bsd-center/BCnMean.lean) gives the exact identity
  $$(n+2)A_n=2(n+1)(n+2)\sum_{a\le n}\frac{T_R(a)}{a(a+1)(a+2)}+T_R(n).$$
  [bws_upper](BWsUpper.lean) bounds the early terms and applies fading to the rest. For every positive $k$ there is a fixed $c$ with $kA_n\le n(H_n+c)$ for all sufficiently large $n$.
* Take $k=8s(4s^2+2)$ and choose $x$ late enough with $H_x\ge c$. [bws_harmonic](BWsHarmonic.lean) gives $H_{2m}\le4s^2H_x$. The lower and upper bounds together would give $(4s^2+2)H_x\le(4s^2+1)H_x$. Since $H_x>0$, [bws_hit](BWsHit.lean) forces a half unit.
* To begin after any positive $b$, additionally exclude all primes through $b$. The remaining charge vanishes up through $b$. Restore the extra primes after finding the half unit, then stack the intervals. This proves [BAUnbounded](../bsd-tail/BAStack.lean) without a choice of a limiting function.

## Where independence enters

The [review of theorem types](../verification/bsd-depth-signs/review.txt#L208) finds ten direct appearances of BUBSD and nine of BUClaim in the checked kernel. All are equivalences. This count alone cannot rule out a proof by combining consequences. To check the relevant conjunction, follow the proof terms in [the same review](../verification/bsd-depth-signs/review.txt#L385) back to the insertion.

The proof of [bpy_chain](../bsd-paired-powers/BPySteps.lean#L79) is especially informative. It destructures one insertion with two unused fields. It uses the point and the test of nested spans in [BSgMeet](../bsd-signal/BSgMeet.lean#L22) to recover [BUFree](../bsd-general/BUSpan.lean#L41) via [bsg_meet](../bsd-signal/BSgMeet.lean#L33). The numerical change at the prime is present in the conjunction. It does not supply that test in this proof. The earlier [BGdPath](../bsd-grids/BGdPath.lean#L26) already mentions BUFree directly.

The first insertion makes the distinction visible. [BSgFresh](../bsd-signal/BSgFresh.lean#L22) asks for a witness for each point of the old span. For the empty span that condition is vacuous. BSgMeet still asks for two positions inside each relevant new span, the second fresh even after adjoining the first. This is a real additional restriction. On the [earlier example](../bsd-depth-mass/README.md#a-check-on-the-same-cubic) the points $(-7/4,13/8)$ and $(-2,0)$ on $y^2=x^3+8$ give the same change of count at 11 and different freedom verdicts. This distinguishes two proposed insertions on one curve. It gives no counterexample to the existential rank statement.

[BWsRun](BWsRank.lean#L22) fixes one span, one collection of marks and one terminal reading before the exclusions. After each finite exclusion, all negative contributions in a further restriction pass the insertion tests for these same final objects. Each insertion still needs its preceding span and the nested-span witnesses. The definition does not require identical proofs or an identical insertion order at different primes.

* [bws_chain](BWsRank.lean#L34) recovers independence from this conjunction without assuming fading.
* [bws_rank](BWsRank.lean#L47) proves that **given fading**, independence is equivalent to such a run. Its forward implication starts with a chain and uses [bpy_steps](../bsd-paired-powers/BPySteps.lean#L53) to supply eventual insertion tests. [bws_restrict](BWsRestrict.lean) then preserves them on the same columns.
* Applying bws_restrict to an arbitrary test requires proof that it holds outside a finite set. One cannot simply supply the desired insertion tests there. The [dependency review](../verification/bsd-depth-signs/review.txt) distinguishes which measurements refer to independence from which theorems prove consequences of an existing chain.

Thus bounded error lets one check a fixed candidate on the contributing primes. Producing a suitable candidate and establishing the required strict inclusions of spans is a separate existence question. In the other direction, unbounded negative weight alone gives no eventual upper bound on the signed double totals. The original [bu_step](../bsd-general/BUClaim.lean#L37) still requires the signed estimate at depth zero and the equivalence between the next estimate and an independent extension at every successor.

## Verification

From the parent directory, these commands use the project's shared guard for Lean.

~~~sh
python3 -B bsd-depth-signs/check_depth_signs.py --build
python3 -B bsd-depth-signs/replay_checked.py
python3 -B bsd-depth-signs/check_depth_signs.py --inventory
python3 -B bsd-depth-signs/test_depth_signs.py -v
python3 -B bsd-depth-signs/readings.py
python3 -B bsd-depth-signs/review_depth_signs.py
~~~

The package imports the local BMdReturn development. Repeating the proof requires its pinned sources, preparation patch, compiler, and the checked objects produced by the build. The checker also supports `--replay` to compile before replay. The general proof inherits Lean types, binding, logic, reduction and kernel checking. Only the closed model uses the existing field construction indexed by Lean natural numbers. There are no external mathematical libraries or numerical proof inputs.

The [build](../verification/bsd-depth-signs/build.txt) collects the successful incremental checks of the final 39 modules, with superseded attempts omitted. The shared limit was 9,536 MiB. The guard stopped BWsDetect after object write, and the checker discarded the output and repeated the check successfully. Both reports are present. All 60 distinct declarations reported no axiom dependencies.

The [fresh replay](../verification/bsd-depth-signs/replay.txt) verified 1,874 object files against the sources, imports, compiler, flags, preparation patch and object hashes. It matched the three binder domains with polar_select, replayed 10,931 declarations in an empty kernel, checked 8,649 theorem statements and rejected a corrupted bws_return. A preceding attempt ended when the guard timed out while reading the process list. The reported replay is a new run under the same guard.

The [inventory](../verification/bsd-depth-signs/summary.json) compares the inherited declarations and proofs with the pinned predecessor, excluding its two wrappers. The general proof uses 7,679 declarations including 6,208 theorems, with 82 inherited host declarations, 14 project primitives and 13 generated recursors. [The 19 package tests](../verification/bsd-depth-signs/tests.txt) check the inventory, fixed candidates and joint restrictions, and reject injected dependencies and changed input domains. The [datum and thermodynamics checks](../verification/bsd-depth-signs/audit.txt) passed 7 and 134 tests respectively. The three locked sources match commit `4fe8bb34e`.

The independent [diagnostics](readings.py) use the existing four sample curves from the intersections branch, four exclusions, nine depths and endpoints through 1,000. They check 144,000 weighted prefixes and 107,496 comparisons between depths. In 63,642 comparisons the earlier filtered weight was positive and strictly below the unrestricted weight with a positive comparison factor. These are finite checks. The Lean proofs quantify over the full domain in [BWsResult](BWsReturn.lean#L23).
