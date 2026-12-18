# Which parameters belong to a prime band?

The [formal return input](RHWindowReturn.lean#L24) is unchanged. Two independent deductions now hold on the **same pair** of tables. The [compact diagonal](../zeta-axis/README.md) supplies all finite sections for the ordinary zeta series. A second calculation concerns traces of prime paths. The two calculations have different zero tests.

## Removing the root choice

Let $n=N(p)$ be a recovered prime norm, $m=N(2s-1)$ and $b=\sqrt n$ the positive root. The shared shift is $z=(2s-1)^2$. The two roots at that prime have sum $t=n+1+z$ and product $n$.

The [equivalence](RHWindowBand.lean#L51) is

$$
\boxed{\operatorname{PrimeBand}(n,s)\quad\Longleftrightarrow\quad
s+s^*=1\quad\land\quad (b-1)^2\le m\le(b+1)^2.}
$$

The left side asks whether there exists a split into adjoints. The right side requires no split. The [stronger conclusion](RHWindowBand.lean#L23) constructs a split and proves that **every** split with those coefficients consists of adjoints. Equality at either endpoint is permitted.

1. From a pair of adjoint roots, the [earlier chart](../trace-powers/RHPowersChart.lean) gives the line equation. The trace of the roots and the trace of their negatives are [bounded above](RHWindowRoots.lean#L46) by $2b$.
2. On the line, $z=-m$ by [the shift identity](RHWindowForced.lean#L54), so $t=n+1-m$ is real. The [endpoint calculation](RHWindowEnds.lean) gives the two displayed squares directly from the recovered arithmetic.
3. Conjugating a split either fixes both roots or exchanges them. In the fixed case the discriminant equals the square of their real difference. Inside the interval its negative is $(2b-t)(2b+t)$, also nonnegative. [Both must vanish](RHWindowForced.lean#L24), which makes the roots agree as rows.

## The first two bands

Put $\gamma=(\sqrt2-1)^2$ and $H=(\sqrt5+1)^2$. The [floor proof](RHWindowFloor.lean) gives $m\ge\gamma$ in every prime band. The [overlap proof](RHWindowOverlap.lean) uses the actual elements $1+i$ and $2+i$. The first band reaches $m=2$. For the second prime the trace of $2+i$ and its adjoint is four, so its lower endpoint is at most two.

For $m\le H$, the following are equivalent in every selected solution.

- $s+s^*=1$ and $m\ge\gamma$.
- The point belongs to the norm-two band or the norm-five band.
- The point belongs to some prime band.

[Every finite trace zero](RHWindowStrict.lean) satisfies the **strict** bound $m>\gamma$, even for paths mixing different primes. [The general theorem](RHWindowSolution.lean) gives finite approximations at each dyadic exponent throughout the two bands. [In the constructed solution](RHWindowReturn.lean#L59), approach by exact roots and measured decay are each equivalent to the same geometric condition when $m\le H$. This last step uses the already proved count bound for that model.

The proof makes no assertion that the bands cover the remaining line. It uses no prime spacing hypothesis.

## Why a second test matters

At $s=(1+i)/2$ the [example](RHWindowSample.lean) realizes all of the internal tests. The trace at $(1+i)^2$ vanishes. The [external diagonal estimate](../zeta-axis/IDENTIFICATION.md#an-exact-check-on-the-trace-interpretation) excludes this value from the zero set of the Riemann zeta function. It also excludes the entire first two bands for the shared shift. This leaves the question of a one-way implication from the global zero criterion into a suitable spectral test at the same parameter.

## Verification

The two new definitions denote non-strict comparison by a square remainder and a collection of proved conclusions. The 18 new theorems use the earlier arithmetic, shifts, prime construction, power approximation and radius estimate. The [entry](RHWindowReturn.lean#L24) has the same outer hypotheses as [local selection](../polarization/RHPolarSelection.lean). The [model](RHWindowReturn.lean#L59) has no outer arguments.

The [kernel ledger](../verification/trace-window/kernel.json.gz) contains 17,389 declarations with 95 generated recursors counted separately. The [driver](replay_window.py) checks that the earlier signatures and dependencies are unchanged. It also checks that the proof of the band overlap uses no trace, limit or external row indexing and that the general trace result uses no observation of the zeta series. The general theorem uses 2,959 theorem statements and the closed model uses 3,639. The [replay log](../verification/trace-window/replay.txt) records both negative tests and the successful readback of 13,908 theorem statements. A readback of an implication retains its hypotheses.

See the [local statements](../verification/trace-window/hypotheses.tsv), [combined statements](../verification/trace-window/theorems.tsv.gz), [dependency paths](../verification/trace-window/routes.tsv) and [counts by scope](../verification/trace-window/scope.tsv). Each new declaration reports an empty axiom list. The proof is relative to the Lean kernel rules. No analytic continuation statement is included in this inventory.

From the RH root run

```sh
python3 -B trace-window/replay_window.py --inventory
python3 -B trace-window/routes_window.py --inventory
python3 -B trace-window/test_window.py
```

For a fresh replay, prepare the [base](../polarization/README.md) and run `python3 -B trace-window/replay_window.py`. The saved run reused hash-matched module compilations and ran the kernel driver in full using a single guarded Lean worker with a 9,536 MiB ceiling.
