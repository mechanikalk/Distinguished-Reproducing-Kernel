# What does agreement at every odd length force?

**Odd repetition fixes a shift for every mark, including composites.** At that shift, the original adjacent swap agrees after one extra application. Two more applications scale both readings by the same number. That is why the tie keeps returning.

This gives a precise answer to the question about reproduction. The [locked datum](../polarization/RHPolarSelection.lean#L46) supplies a solution in which we can perform the comparison. For the stated swap, the five-step tie forces the whole odd sequence. We found no deduction that reproduction requires selecting that tie as the test of a restriction. Indeed the very same recovered solution contains a reading that passes and another that fails for the same mark. Requiring one nonzero shift to pass simultaneously for every mark is impossible.

## One endpoint that distinguishes two meanings of “all odd”

A dimension here counts restrictions on a path. Appending a slot increases its length by one. The underlying geometry stays fixed. Use the two initial orders of norms

$$
A=(2,5,9,13),\qquad B=(2,9,5,13).
$$

The Gaussian integer $q=2$ is **composite**, since $2=(1+i)(1-i)$ and each factor has norm 2. As a single mark its norm is $N=4$. Put $z=(2s-1)^2=-5$. The entries in the second column are appended norms. The last two columns are the ordinary RH traces.

| Total steps | Appended norms | Trace from A | Trace from B |
|---:|---|---:|---:|
| 5 | 4 | 166 | 166 |
| 6 | 4, 4 | 216 | −664 |
| 7 | 4, 4, 4 | −664 | −664 |
| 9 | 4, 4, 4, 4, 4 | 2,656 | 2,656 |
| 9 | **2, 2**, 4, **2, 2** | −4,184 | 1,096 |

The first nine-step row continues the repetition. The second changes how we read the **same product as the seven-step row**. At the level of marks, replace the first and last copies of $q$ by their two factors in opposite orders.

$$
(q,q,q)\ \longrightarrow\ (1+i,1-i,q,1-i,1+i).
$$

Both tails still multiply to 8. Taking the four initial marks to be $1+i,2+i,3,3+2i$ puts both seven-step paths and both refined nine-step paths at exactly $-72+264i$. The shift, the base comparison and the endpoint are unchanged. Splitting two slots preserves odd length. The new trace gap is $-5280$.

It matters which paths are included in the conjunction. Repeating the same mark forever never performs this comparison.

## What follows from the datum in Lean?

The [entry theorem](OddReturn.lean#L54) uses the same three input binders as polar_select, including both return equalities. It gives the comparison laws, a witness and their recording on the same selected solution at every recovered unit. The [closed model](OddModel.lean#L18) instantiates it using polar_closed and polar_recover.

### Which restrictions are allowed?

The [local two readings](../prime-selection/RHProbeStep.lean#L25) on a scalar pair work for any aligned mark with the stated norm, frames and squared displacement. [NormStep](../RHPrimeOrder.lean#L20) writes the output as

$$
H'=H+zU,\qquad U'=nU+H',\qquad
F_n=\begin{pmatrix}z+n&1\\z&1\end{pmatrix}.
$$

There is no primality test in this formula. The [original prime walk](../prime-selection/RHProbeWalk.lean#L25) separately requires PrimeEquation on every extension. The older [cover step](../RHDepth.lean#L25) uses no arithmetic in the definition of immediate inclusion. The [equivalence with a prime multiplier](../RHDepth.lean#L46) has its own hypotheses. Here we deliberately allow each local reading before requiring a cover. A composite read as a single mark is not being asserted to be a valid edge of the prime walk.

### What does the odd condition actually say?

For the nondegenerate swap $a,b,c,d$ versus $a,c,b,d$ take $b\ne c$ and $a\ne d$, keeping the same nonzero shift. The [odd reading predicate](OddReading.lean#L29) runs two columns on both paths, starting at the RH basis $(1,1),(0,1)$. After one copy of the chosen norm $N$, close the set of readings under two more copies. Require equality of the diagonal readings $U-V+G$ in every resulting pair. This covers lengths $5,7,9,\ldots$ by predicate closure, without a finite cutoff. We use "odd" only for this stated family unless a different quantifier is given.

The [translation from actual readings](OddReading.lean#L93), [four-step calculation](OddSwap.lean#L103) and [comparison theorem](OddSwap.lean#L156) give the following equivalence in the recovered row arithmetic. In ordinary coordinates it reads

$$
\boxed{\ \text{Every odd trace pair agrees}\ \Longleftrightarrow\
        \text{the five-step pair agrees}\ \Longleftrightarrow\ z+N+1=0.\ }
$$

The four-step gap is $z(c-b)(d-a)$. [One more application](OddTail.lean#L54) multiplies it by $z+N+1$. If the result vanishes, [two further applications](OddTail.lean#L36) multiply each coordinate by $-N$. In matrix language $F_N^2=-NI$. This proves the entire conjunction. At a nonzero Gaussian norm, the even repetitions retain a nonzero multiple of the original gap. The same argument explains the earlier [odd power theorem](../hp-prime/HJParity.lean#L50), which assumes a prime walk and concerns zeros of powers of a single trace. Our test compares two traces that can be equal and nonzero.

### Which choices survive on the same solution?

- [Every nonzero Gaussian mark has a suitable shift](OddJoint.lean#L36). In complex notation it has $s=(1\pm i\sqrt{N+1})/2$. This is existence separately for each mark.
- [The concrete witness](OddJoint.lean#L65) uses the smaller swap $(2,2,5,5)$ against $(2,5,2,5)$, with two genuine Gaussian prime norms as the initial labels. The [composite mark](OddMark.lean#L20) of norm four passes at $-5$ and fails at the shift $-3$ supplied by norm two. This disproves an unconditional requirement on every allowed reading, and the implication from odd agreement to irreducibility.
- [A single nonzero shift cannot serve two distinct norms](OddJoint.lean#L21). For norms two and five the two five-step gaps are $9z(z+3)$ and $9z(z+6)$. Their only common root is $0$. Thus even if we keep only odd lengths, demanding agreement for all these choices leaves the midpoint $s=1/2$. At $z=0$ upper triangularity gives $T=1+\prod n_j$, so all finite comparisons at a fixed product pass. See also the original [all-endpoints theorem](../RHMidpoint.lean#L33) under its reading hypotheses.
- [A different comparison detects every proper split](OddRefine.lean#L53). Apply the mark to the second column $(0,1)$ and compare its final flux with the flux after two nonunit factors. The two fluxes are $1$ and $1+z$. At a nonzero shift, equality for **every** such split is equivalent to PrimeEquation on nonzero Gaussian nonunits. This is a proved equivalence for a defined test. It supplies no extra premise that demands the test.

## What if we strengthen “all odd”?

The following arguments are external consequences of the same update, separate from the new Lean statements.

**All permutations at each odd length.** Take one repeated norm $N$ and two exceptions different from $N$, with the exceptions allowed to equal one another. At each odd length at least five the common shifts for all orders are $0$ and $-1-N$ by the [full classification](../trace-agreement/ALL-ORDERS.md). At $-1-N$ the pairs of repeated steps reduce to scalar matrices. Thus the same composite counterexample works for this stronger family. Other arrangements of multiplicities can already force zero at an odd length.

**All odd ways of grouping unrestricted factors at an endpoint.** Even one fixed fifth power suffices to rule out a common nonzero shift. Choose any mark of norm $x>1$. The words $(x,x,x^3)$, $(x,x^2,x^2)$ and $(x,x,x,x,x)$ are ways of reading its fifth power in three or five steps. The first two traces differ by $zx(x-1)^2(z+x+1)$. At the only possible extra root, $z=-1-x$, their trace is $-x(x^3-x)$ while the five-step trace is zero. This excludes even primitive starting marks. Arbitrary regrouping into powers is stronger than splitting a particular restriction.

**All proper refinements of designated slots.** Keep the four-step swap fixed. The five-step tie chooses the shift. If $q=rs$ is any proper two-factor split, set $A=N(r)$, $B=N(s)$ and $N=AB$. Compare the seven-step tail $(N,N,N)$ with the nine-step tail $(A,B,N,B,A)$ by testing each tail on both base orders. Every proper split breaks the tie at the original shift. The [proof for arbitrary refinements](REFINEMENT.md) establishes this for any number of factors. For two factors the [five- and nine-step criterion](REFINEMENT.md#five-and-nine-steps-suffice) suffices. The irreducible direction holds because there is no proper split to test. A single split of a single slot could have changed parity, so testing only odd subdivisions of one slot would miss the norm-four example.

**The open step** is whether exact return selects invariance when two designated slots are replaced by opposite factorizations, or an equivalent requirement on the selected geometry. Invariance at a common endpoint with arbitrary subdivisions would be too strong. The original immediate-image criterion already distinguishes primitive restrictions by the absence of intermediate images. Odd repetition by itself does not recover that criterion.

## Verification

Run these commands from the RH root. The fresh replay needs the project's prepared compiler, local compiled suppliers and predecessor proof archive. The saved inventory check and exact calculations run separately.

~~~sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B trace-agreement/check_agreement.py --inventory
python3 -B odd-agreement/test_odd.py
python3 -B odd-agreement/check_odd.py --inventory
python3 -B odd-agreement/test_audit.py
python3 -B odd-agreement/check_odd.py --replay
~~~

The [exact checks](test_odd.py) compare ordinary products with the RH basis, check the five repeated norms through length 20, test 7,200 placements of the two exceptional labels, and evaluate 1,360 proper refinements with two through five factors. They include both explicit Gaussian endpoints. The unbounded statements use proofs rather than extrapolation from those finite runs.
