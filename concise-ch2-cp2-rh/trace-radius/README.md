# Which part of the critical line can prime traces reach?

In [the same selected pair](RHRadiusReturn.lean#L79), two critical parameters behave differently. The prime $1+i$ supplies an exact zero at shift $-3$. At the midpoint $s=1/2$ there is no measured decay, even with the paths and parameters varying together.

[The entry theorem](RHRadiusReturn.lean#L21) has the same hypothesis as [local selection](../polarization/RHPolarSelection.lean#L46). This consists of one positive entry, the projection equality and the return equality on a unit direction. It works at every unit and every recovered turn, with the same two tables as before. It proves the result before invoking the rule for recording it as a member.

## The two constraints

Let $N(x)=xx^*$, $d=2s-1$ and $z=d^2$. Write $\tau$ for the trace of a finite path evaluated at $z$ and $D$ for the norm of its endpoint. [The finite theorem](RHRadiusInequality.lean#L35) gives a nonnegative real square $R$ satisfying

$$
(1+D)N(d)+N(\tau)=(1+D)(\sqrt{2}-1)^2+R.
$$

This holds for every path, including the initial columns. In particular, [measured decay](../trace-gap/RHGapLimit.lean#L22) requires **both**

$$
s+s^*=1,\qquad N(2s-1)\ge(\sqrt{2}-1)^2.
$$

The [first constraint](../trace-gap/RHGapLimit.lean#L32) places the parameter on the critical line. The [second](RHRadiusLimit.lean#L23) excludes a neighborhood of its midpoint. Since approach by exact trace roots implies decay, the same exclusion holds for such limits. With ordinary complex coordinates $s=1/2+it$ the second constraint reads $2|t|\ge\sqrt{2}-1$.

Neither implication asserts that every point satisfying these constraints is reached. The [subsequent prime-power construction](../trace-powers/README.md) reaches the boundary within every positive tolerance in a constructed solution, while excluding an exact zero there for every finite path. The bound uses the smallest prime norm. This proof gives no sufficiency test for the other intervals discussed in [the earlier external calculation](../LOOPS.md#how-restrictive-is-approximation).

## Where the constant comes from

[Each reading edge](RHRadiusScale.lean#L58) supplies a prime and a positive count $n$. The value one would make the prime a unit. Thus $n=2+r$ for some $r\ge0$. The recovered prime $1+i$ attains two. [Take](RHRadiusScale.lean#L24) $b>0$ with $b^2=2$, $a=b-1$ and $c=a^2$. Their [rows are unique](RHRadiusInequality.lean#L22).

A step sends $(u,h)$ to $(x,j)$ where $j=h+zu$ and $x=nu+j$. [Changing the flux coordinate](RHRadiusFlux.lean#L44) to $H=h+au$ and $J=j+ax$ gives

$$
bx=nu+J,\qquad J=bH+Zu+ar u,\qquad Z=b(z+c).
$$

The coefficient $b^2=2$ absorbs the smallest step norm. The excess $arN(u)$ is nonnegative at every step. Consequently [the transformed pairing](RHRadiusGain.lean#L31) satisfies

$$
J(bx)^*=n\big(H(bu)^*+Z N(u)+arN(u)\big)+N(J).
$$

The proof follows [both columns](RHRadiusColumns.lean#L37) of the original path. The forward calculation starts at $(0,1)$ and keeps one unit from the first step. The reverse calculation keeps $D$ from the terminal column $(0,-D)$. At the intermediate position $v$ the two copies of $av$ cancel. For the noninitial case [this gives](RHRadiusPair.lean#L23)

$$
b\tau v^*=W+ZU,\qquad W\ge1+D,\qquad U\ge N(v).
$$

Suppose $N(d)+j_0\le c$ for some $j_0>0$. [The real sum](RHRadiusMargin.lean#L31) is $Z+Z^*=b((d+d^*)^2+2(c-N(d)))\ge2j_0$. The [norm expansion](RHRadiusCross.lean#L21) now gives

$$
2N(\tau)N(v)= W^2+N(ZU)+WU(Z+Z^*).
$$

The positive $W^2$ excludes $N(v)=0$ in this case. [Cancelling](RHRadiusCross.lean#L48) gives $N(\tau)\ge(1+D)j_0$. The initial path has normalized value two. The [window argument](RHRadiusWindow.lean#L22) preserves a positive lower bound near any parameter with $N(d)<c$. It uses the compact distance, without choosing sequences or assuming completeness.

## Proof scope

The four new definitions name the recovered scale, the transformed flux, its pairing and the column induction statement. None is an input condition. The [critical midpoint](RHRadiusCritical.lean#L43) separates two predicates on the same recovered geometry. It is not an example of a zeta zero. An implication from analytic zeta zeros to measured trace decay remains unproved, as does the Riemann hypothesis in this development.

## Verification

The replay checked 17,290 declarations and 13,819 complete theorem statements. All 28 new theorems and all four definitions have empty Lean axiom reports. The checker rejected a deliberately corrupted proof of `radius_return`.

The radius proof uses 580 theorems. Its dependencies contain neither `Critical` nor the exact-root theorem nor `TraceApproach`. The joint theorem then combines the two independent constraints. The general entry point takes the same input as `polar_select` and has no dependency on `DistinctAxis`. The closed example has no outer parameters and uses the earlier model, which proves that property internally.

The [short table](../verification/trace-radius/hypotheses.tsv) records the new theorem types and their outer hypotheses. The [full table](../verification/trace-radius/theorems.tsv.gz) includes all the theorem statements in the replay. The number of outer proposition binders is a syntactic count. One such binder may contain a conjunction, and a conclusion may itself be an implication.

The [replay](../verification/trace-radius/replay.txt) and [dependency checks](replay_radius.py) cover the eight groups listed in [the report](../verification/trace-radius/totals.json). The [shared checker](../trace-gap/trace_audit.py) compares the previous ledger and checks for extra declarations. A successful replay verifies these statements relative to Lean's kernel rules.

From the package root, check the saved evidence and run the independent arithmetic tests with

```sh
python3 -B trace-radius/replay_radius.py --inventory
python3 -B trace-radius/test_radius.py
```

The [arithmetic test](test_radius.py) evaluates companion polynomials exactly on 1,365 words of lengths zero through five over the norms 2, 5, 9 and 13, with 135 rational complex inputs per word. A four-step word of norm-one factors violates the inequality and illustrates the role of primality.

For a fresh empty-kernel replay, prepare the [existing base build](../polarization/README.md) and run `python3 -B trace-radius/replay_radius.py`. It uses one guarded Lean worker at a time, capped at 9,536 MiB, and writes the results under `.build/trace-radius-replay`.
