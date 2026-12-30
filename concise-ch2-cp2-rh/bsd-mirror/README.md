# What the zero prime entries force

**[BUBSD](../bsd-general/BUClaim.lean#L26) remains open.** For every nonsingular short equation with $A=0$ or $B=0$, the first conjunct of [bwy_claim](../bsd-weight-return/BWySplit.lean#L48) now follows from the original datum. It asks for the full marked prime test [BWsRun](../bsd-depth-signs/BWsRank.lean#L22) at depth zero. The second conjunct still asks whether that test agrees with fading at each depth.

[The direct theorem](BYaDirect.lean#L41) takes the input of [polar_select](../polarization/RHPolarSelection.lean#L46). Its [conclusion](BYaDirect.lean#L23) keeps one equation, its original nonzero mask $h$, and its actual coefficient $F$ throughout. [The combined theorem](BYaReturn.lean#L25) records this on the same tables as the earlier results. The restriction to the two families belongs to this partial result. The definitions of the datum, the rank question and both observations are unchanged.

## The premise removed

Write $G_i$ for any reading of the row after $i$ full divisor passes. For a positive exclusion $t$ the earlier [negative prime-power weight](../bsd-tail/BACharge.lean#L20) is

$$
V_i(n;t)=\sum_{\substack{p^a\le n,\ a\ge1\\p\nmid t}}
           \frac{\max(0,-G_i(p^a))}{p^a}.
$$

Lean clears the fractions by a positive common multiple of $1,\ldots,n$. [bya_mass](BYaMass.lean#L53) proves that for each level $k$, all sufficiently late readings reach $k$, for **every** permitted clearing. Neither a signed bound nor the existence of an independent point enters the proof. For comparison, [bxy_mass](../bsd-column-weight/BXyDirect.lean#L37) uses an eventual quadratic bound for arbitrary equations at depth zero.

[bya_run](BYaMass.lean#L70) consequently proves, for either family and at each depth $i$,

$$
\texttt{BWsRun}(A,B,h,i)\quad\Longleftrightarrow\quad
\texttt{BUIndependent}(A,B,i).
$$

The earlier [bwy_run](../bsd-weight-return/BWyRun.lean#L48) splits that test into independence and unbounded weight after every finite exclusion. The new proof supplies the second factor. The empty chain supplies the first at zero.

## How the one row pays for the estimate

At a retained prime $p$ with $F(p)=0$, [the original recurrence](../bsd-column-weight/BXyZero.lean#L42) gives $F(p^2)=-p$. This contributes $1/p$. The issue is whether enough distinct squares contribute after any prescribed exclusion.

1. **Read the affine counts.** With $A=0$, [bcl_axis_trace](../bsd-cancellation/BClAxis.lean#L53) forces a zero at retained $p\ne3$ when $3\nmid(p-1)$. With $B=0$, [bcl_zero](../bsd-cancellation/BClZero.lean#L42) and [the root test](../number-theory/CountClass.lean#L115) do so at retained odd $p$ when $4\nmid(p-1)$. Write $v$ for the applicable modulus. Reserve one such zero prime $q$ outside the exclusions using [bcl_axis](../bsd-cancellation/BClAxis.lean#L76) or [bcl_blank](../bsd-cancellation/BClZero.lean#L64). The temporary support $T$ includes the requested exclusions, the mask, 3 and $q$.
2. **Choose a translation before the cutoff.** [bya_shift](BYaShift.lean#L57) chooses $d\equiv2\bmod v$ divisible by every prime of $T$ that misses $v$. If $i>d$ avoids $T$ and has unit residue, $i-d$ still avoids $T$ and has residue $-1$. For primes dividing $v$, this follows from $v\mid(i-d+1)$.
3. **Take a single cutoff.** Write $X$ for the reciprocal sum up to $n$ avoiding $T$. [bya_big](BYaBig.lean#L48) chooses $n$ with $X>0$ and $X\ge(q-1)d$. It uses the existing [doubling argument](../bsd-descent/BDsHarmonic.lean#L66) and the finite estimate below. [bya_cover](BYaCover.lean#L24) then selects a product $s$ of zero primes outside $T$ containing every such prime through $n$. The product may include repetitions or larger zero primes. Every index surviving both exclusions through $n$ has residue 1, by [factoring the index](../bsd-cancellation/BClAxisPrime.lean#L21).
4. **Compare two readings.** Write $Y$ for the reciprocal sum after this second exclusion and $m$ for the count avoiding $s$ through $s$. With one clearing $L$, Lean actually compares $LX$ and $LY$. [bya_density](BYaDensity.lean#L23) gives $mX\le sY$. At a new prime $p$, [each lost multiple](BYaDensityStep.lean#L23) $pj$ maps to a distinct old index $j$ with $p$ times the weight. Repeated factors preserve the fraction. In the other direction [bya_upper](BYaUpper.lean#L23) gives $2Y\le X+d$. Each survivor above $d$ translates to a distinct discarded index of at least the same weight. The first $d$ positions cost at most $d$.
5. **Restore the reserved prime.** [bya_compare](BYaCompare.lean#L23) clears $X$ from
   $$
   2(q-1)mX \le (q-1)s(X+d) \le qsX.
   $$
   Since $q\nmid s$, the count avoiding $qs$ through $qs$ is exactly $(q-1)m$. Thus [bya_axes](BYaHit.lean#L22) supplies a period with at most half its positions surviving. All prime factors are zero columns of the original coefficient and miss both $h$ and $t$.
6. **Return to the original coefficient.** [bya_hit](BYaHit.lean#L74) applies [bxy_zero](../bsd-column-weight/BXyZero.lean#L76) to the period. Its distinct prime squares suffice for half a unit. [bya_block](BYaMass.lean#L22) places the contribution beyond any chosen position, returning to the requested exclusion. Stacking disjoint intervals gives unbounded weight at zero. [The existing transfer](../bsd-weight-return/BWyTransfer.lean#L47) then carries it to every layer.

## What intersects at the same prime

[BYaJoint](BYaJoint.lean#L24) fixes the layer before applying any condition already supplied outside a finite set of primes. One exclusion works for every level. Each negative term in that restricted row has a prime satisfying the condition, the [grid test](../bsd-column-test/BXqGrid.lean), the [column comparison](../bsd-column-test/BXqLink.lean) and the earlier-layer sign tests. Its very index gives [BUlBand](../bsd-uniform-loss/BUlBand.lean#L21) for the full signed rows. [BWsTogether](../bsd-depth-signs/BWsTogether.lean#L22) uses one threshold for every earlier layer at a requested level. The further selection of contributing columns can vary with the endpoint.

The loss bound concerns $T_{|G|}(n)-|T_G(n)|$, where $T_G(n)=\sum_{j\le n}(n+1-j)G(j)$. The negative weight omits the positive terms and indices with multiple distinct prime divisors. Even when all these conclusions hold together, the proof still needs to compare the **remainder** $|T_G(n)|$ to $n^2$ for every multiplier on the entire tail. At zero the empty chain requires that bound. At each successor the issue is whether the next bound holds exactly when a chain admits a free extension, as in [bu_step](../bsd-general/BUClaim.lean#L37).

[The example](BYaExample.lean#L23) adds the full marked test at depth one to the free family starting at $y^2=x^3+8$. Given any positive $n$, a rescaling in this family has both the marked test and $2T_1(n)=n^2+n$ at that endpoint. The presentation is chosen after $n$. This rules out a uniform cutoff across presentations and leaves the tail of each fixed row open.

## Review of the conjunctions

The [statement index](../verification/bsd-mirror/review.txt#L5) finds the same two maximal shared definitions on the two sides of the original claim, `BUError` and `rc_count`. The incidence test uses exact rational zeros and closure under lines. The coefficient counts congruence cells and applies the signed scans. Both use the same discrepancy. The shared definitions alone supply no equality between these observations.

There are 35 innermost joint occurrences of `BUIndependent` and `BOFades` in the indexed statements and definitions. A joint occurrence can have several logical roles.

| Existing result | Role of the conjunction |
| --- | --- |
| [bws_rank](../bsd-depth-signs/BWsRank.lean#L47) | Fading is an input to the old equivalence with the marked prime test. [bya_run](BYaMass.lean#L70) removes that input for the two families. |
| [bzk_rank](../bsd-finite-span/BZkRank.lean#L57) | The first chain test gives independence. The second, with a different tail condition, gives independence together with fading. Supplying the first chain does not supply the second. |
| [BMagResult](../bsd-magnitude/BMagReturn.lean#L23) | The failure of fading concerns the row of magnitudes. The signed row's fading occurs as a hypothesis. |
| [BMvResult](../bsd-moving-prime/BMvReturn.lean#L22) | The depth-zero meeting condition and depth-zero fading are equivalent. A proof of the meeting condition is still required. |
| [bwy_claim](../bsd-weight-return/BWySplit.lean#L48) | The first factor follows from [bya_core](BYaDirect.lean#L33) on the two families. The other factor compares the marked test to fading at the same depth. |

The index makes the search reproducible. The absence of a supplier in this review does not prove that the comparison is impossible.

## Checks

[Guarded build](../verification/bsd-mirror/build.txt) · [Kernel replay](../verification/bsd-mirror/replay.txt) · [Inventory](../verification/bsd-mirror/summary.json) · [Conjunction review](../verification/bsd-mirror/review.txt) · [Tests](../verification/bsd-mirror/tests.txt) · [Datum checks](../verification/bsd-mirror/audit.txt)

The fresh build checked 27 declarations in 17 files. The empty-kernel replay checked 12,463 declarations, including 9,891 complete theorem statements, and rejected a corrupted return proof. Of these, 7,450 theorems belong to the general proof without `Nat` or the field model. The [closed witness](BYaModel.lean#L21) uses the existing model.

The direct proof has 4,316 declarations in its dependency graph. It uses the original signed totals but has no dependency on `BOThin`, `BOFades`, `BEAfter`, `BUClaim` or `BUBSD`. The graph of [bya_mass](BYaMass.lean#L53) also excludes `BUIndependent`, `BUChain`, `BUFree` and `BWsRun`. The example separately reuses a comparison of fading across presentations. That comparison leaves the truth of fading open.

The [finite checks](readings.py) use the original coefficient reader and supply no Lean inputs. Each [sample row](../verification/bsd-mirror/readings.txt) gives $A,B,t$, the retained zero primes whose squares are at most 1,000, their weight at depth zero, and the uncut signed double total at depth one. Only the prime selection depends on $t$.

From the compact-dual directory run

~~~sh
python3 -B bsd-mirror/check_mirror.py --build
python3 -B bsd-mirror/replay_checked.py
python3 -B bsd-mirror/review_mirror.py
python3 -B bsd-mirror/test_mirror.py -v
python3 -B bsd-mirror/readings.py
~~~
