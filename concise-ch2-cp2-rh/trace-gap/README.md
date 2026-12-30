# How small can an actual prime trace be?

The [subsequent radius argument](../trace-radius/README.md) shows that the line equation alone cannot supply the decay condition studied here.

[The entry theorem](RHGapReturn.lean#L22) takes the **same input** as [local selection](../polarization/RHPolarSelection.lean#L46). It requires one positive entry and the two local return equalities. For each unit it recovers the two tables and proves the result for every recovered quarter turn. The proof then records the result in the solution.

Write $N(x)=xx^*$, $d=2s-1$, $z=1-4s(1-s)=d^2$ and $R=(d+d^*)^2$. For a finite [path trace](../RHColumns.lean#L31) $\tau$ let $D=N(y)$ be the norm of its endpoint. [The bound](RHGapBound.lean#L22) has two cases.

* The initial columns give $\tau=2$, $D=1$, hence $N(\tau)/(1+D)=2$.
* After a step the proof constructs a nonnegative real square $q$ with
  $$N(\tau)=(1+D)R+q.$$

The proof uses scalar row agreement. It works with repeated names for a scalar and compares products directly, so the normalization needs no choice of a representative or scale.

## How the factor arises

[Each step](RHGapCount.lean#L21) has a prime norm $n\ge 1$. It sends $(r,h)$ to $(r',h')$ with $h'=h+zr$ and $r'=nr+h'$. Thus

$$h'(r')^*=n(hr^*+zN(r))+N(h').$$

The [two columns](RHGapColumns.lean#L22) start at $(1,1),(0,1)$ and end at $(u,h),(v,g)$. They satisfy $ug-vh=D$ and $\tau=u+g-v$. Write $C_z$ for the [set of sums](RHGapCone.lean#L21) $W+zM$ with $W,M\ge 0$.

1. Propagating the second column forward gives $gv^*=1+C_1$, with $C_1\in C_z$.
2. Take $v$ times the first column minus $u$ times the second on the same path. This starts at $(v,g-\tau)$ and ends at $(0,-D)$. [Propagating back](RHGapStep.lean) retains the final squared flux $D^2$ and the initial mass $N(v)$. This gives $-(g-\tau)v^*=D+zN(v)+C_2$ with $C_2\in C_z$.
3. [Adding](RHGapPair.lean) gives $\tau v^*=W+zM$ with $W\ge 1+D$ and $M\ge N(v)$. These weights come from the path itself. The [earlier identity](../residual/RHResidualIdentity.lean#L19) now gives

$$N(\tau)N(v)=(W-MN(d))^2+WM R.$$

[Cancellation](RHGapWeights.lean#L66) proves the estimate when $N(v)>0$. [The zero case](RHGapEstimate.lean#L22) forces $R=0$ directly and requires no division.

## Sharpness and limits

For every internal Gaussian prime of norm $n$, the [one-step equality case](RHGapSharp.lean#L23) takes $z=1+n$ and $d^*=d$. It gives $\tau=2z$ and $R=4z>0$. In particular, the coefficient cannot be increased uniformly over all words. For $1+i$ the norm is two. At $z=3$ the trace is six and $36=3\cdot12$. At the different shift $z=-3$ the same prime has a trace zero on the line. [An unconditional example](RHGapReturn.lean#L85) realizes both cases in one model.

[TraceDecay](RHGapLimit.lean#L22) means that for every internal $\varepsilon>0$ there is a parameter $r$ and an actual path at $r$ with both

$$\operatorname{dist}_{\rm compact}^2(s,r)<\varepsilon,\qquad N(\tau)<(1+D)\varepsilon.$$

[Measured decay forces $s+s^*=1$](RHGapLimit.lean#L32). If $R(s)>0$, [the change estimate](RHGapChange.lean#L37) keeps $R(r)$ bounded below in a sufficiently small neighborhood. Taking the tolerance below that bound and below two excludes both cases. The parameter and the path can vary together. [Approach by exact roots](RHGapLimit.lean#L62) implies decay, but the decay proof does not use the exact-root theorem.

**Open step.** An analytic zeta zero would have to supply such witnesses, or another route to the line. Neither an arbitrary weighted sum nor the existence of some prime roots supplies that implication. The proof studies the given finite recurrence and does not establish its uniqueness among dynamics. The Riemann hypothesis remains open here.

## Verification

[The empty-kernel replay](../verification/trace-gap/replay.txt) checked 17,258 declarations including [13,791 full theorem statements](../verification/trace-gap/theorems.tsv.gz). It rejected a deliberately corrupted proof of `gap_return`. All 31 new theorems and the two definitions `WorkCone` and `TraceDecay` have empty Lean axiom lists. Neither definition occurs in the entry hypothesis.

The [local table](../verification/trace-gap/hypotheses.tsv) shows the outer proposition binders and the complete types. A binder can contain several conditions. The [audit](../verification/trace-gap/totals.json) checks the prior 13,760 theorem records, the exact entry input, and the dependencies of eight results. The example uses the earlier constructed model. The general proof does not use `DistinctAxis`. The kernel checks establish the formal statements with their stated hypotheses. Membership is proved after the result and supplies no extra inference rule.

From the package root, the first command verifies saved evidence. The second requires the existing [polarization build](../polarization/README.md) and runs a fresh replay with one guarded Lean worker at a time, capped at 9,536 MiB. It writes under `.build/trace-gap-replay`.

```sh
python3 -B trace-gap/replay_gap.py --inventory
python3 -B trace-gap/replay_gap.py
```
