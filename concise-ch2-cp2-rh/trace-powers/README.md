# Prime powers and the edge of the critical trace region

The [closed example](RHPowersReturn.lean#L60) separates two questions at one parameter. At
$$
s_0=\frac{1+i(\sqrt2-1)}2
$$
**no finite prime path has trace zero**. Yet for **every positive scalar tolerance** $a$ in this model, there is an exact trace zero at a parameter $r$ with $4N(r-s_0)<a$. Here $N(x)=xx^*$ and $i$ is a recovered quarter turn. The parameter, prime and trace zeros all belong to the same solution.

## Returning to the datum

[The entry theorem](RHPowersReturn.lean#L21) has the identical input to [local selection](../polarization/RHPolarSelection.lean#L46). It requires a positive entry, the projection equality and return of comparisons on each unit direction. At every unit it produces both tables, the original input, the trace results and the membership rule. It proves the conjunction before recording it.

Start instead with either output face $F$. [The reverse proof](RHPowersFace.lean) takes the normalized relation $R=\mathrm{ContactLevel}(\mathrm{Links}(F))$. It recovers every comparison of $Q$ by an equivalence, proves the same local input for $R$, and obtains the trace results on exactly the same pair of tables. No equality between names of identical rows is required in the general theorem.

| Statement | What is supplied | What is proved |
| --- | --- | --- |
| [powers_return](RHPowersReturn.lean#L21) | The formal return input on a relation | The two tables at each unit and the combined record |
| [powers_solution](RHPowersSolution.lean) | A selected pair | The finite estimates and the exclusion at the repeated root |
| [powers_face](RHPowersFace.lean) | A selected pair at a self-contact | Recovery from either actual face |
| [approach_witness](RHApproachAll.lean) | No parameters | A constructed solution and a count for each positive tolerance |
| [powers_model](RHPowersReturn.lean#L60) | No parameters | One solution with the full approach theorem and its record |

The four new definitions specify objects used downstream. [DyadicPhase](RHPowersPhase.lean#L23) describes a unit phase with a prescribed power and error bound. [PrimeBand](RHPowersChart.lean#L23) tests the local roots for adjointness. [PowerApproximation](RHPowersNet.lean) gives the exact zero and error certificate. [PowerConclusions](RHPowersSolution.lean) collects the output of the proof so that it can be applied to both presentations. None occurs in the hypothesis of selection.

## What a repeated prime contributes

Let $p$ be any recovered Gaussian prime, $n=N(p)$ and $z$ a scalar shift. The two roots satisfy
$$
\alpha+\beta=n+1+z,\qquad \alpha\beta=n.
$$
For every recovered count $k$, [the trace at $p^k$](RHPowersTrace.lean#L58) is realized with value $\alpha^k+\beta^k$. Every split into two roots gives the same sum. At $k=0$ this is the initial trace $2$.

A step takes $(u,h)$ to $(x,h')$ with $h'=h+zu$ and $x=nu+h'$. Setting $y=h+(\alpha-1)u$ gives [the update](RHPowersStep.lean#L44)
$$
x=\beta u+y,\qquad y'=\alpha y.
$$
The [two columns](RHPowersPath.lean) then give the two powers without division by $\alpha-\beta$. In particular the proof covers coincident roots.

## Finite approximation on the adjoint locus

Put $z=(2s-1)^2$. The test at $n$ is $\beta=\alpha^*$ for a split as above. It makes no reference to trace zeros or convergence. The proof [derives criticality](RHPowersPoint.lean#L37), $s+s^*=1$, at every parameter passing this test.

Write $b=\sqrt n>0$ and $u=\alpha/b$. [The parameter itself](RHPowersChart.lean#L62) supplies a turn $\iota$ such that $2s-1=\iota |b-u|$. For every count $d$ and $k=2^d$, [a unit phase](RHPowersPhase.lean#L44) $v$ satisfies
$$
v^k=T,\qquad T^*=-T,\qquad T^2=-1,\qquad kN(u-v)\le2.
$$
The induction takes a square root and uses the parallelogram identity to select a sign with $N(u+v)\ge2$. The product $N(u-v)N(u+v)=N(u^2-v^2)$ gives the next estimate. This is an existence proof. It makes no uniqueness claim for the approximating phase.

Take $2r-1=\iota |b-v|$. The powers of $bv$ and $bv^*$ cancel. [The resulting path](RHPowersZero.lean#L37) has zero trace at the shift of $r$. [Contraction](RHPowersContract.lean#L50) and [the compact measurement](RHPowersDistance.lean#L25) give
$$
4D=(|b-v|-|b-u|)^2\le N(u-v),\qquad D=N(r-s).
$$
Thus $2kD\le1$. The [same exponent](RHPowersNet.lean) works for every prime and every target in its band.

For precision $j$, [take $d=2j$](RHPowersCounts.lean). The recovered count induction proves $2^{2j}>2j$, giving $4jD<1$. The same zero meets the [exact tolerance test](../RHTraceLimit.lean#L40) $4D<a$ for every $a$ with $ja\ge1$. The general theorem does not assume that every positive tolerance has such a count.

## All positive tolerances in the constructed model

The closed proof recovers the extra fact from the ordered scalar line already used for existence. Each field element occurs at a finite quadratic stage. Its [stage bound](RHApproachBound.lean) supplies a numeral above the element, and the ordered line turns the nonnegative difference into a square. The proof uses the bound stored in the construction of that stage. This part of the existence proof uses Lean's inductive natural numbers to follow the stages. The general finite trace theorem uses the counts recovered inside the geometry.

[The coordinate argument](RHApproachAxis.lean) recovers addition on the normalized axis and computes diagonal measurements using the field pairing. A [square on the axis](RHApproachCount.lean) therefore has a count above it. Apply this to the inverse of $a>0$ and multiply by $a$. The result is an internal count $j$ and a nonnegative remainder $y$ satisfying $ja=1+y$.

[The final step](RHApproachAll.lean) uses this $j$ in the finite estimate, for each positive tolerance. It proves both [TraceApproach](../RHTraceLimit.lean#L40) and [TraceDecay](../trace-gap/RHGapLimit.lean#L22) at every point passing the adjoint test in the constructed example. The [closed theorem](RHPowersReturn.lean#L60) also records this result as a member of the same pair. The four files beginning with `RHApproach` are used only on the model branch. Extending this assertion to all selected models is open.

## Why the endpoint is different

At $p=1+i$ we have $n=2$. At $s_0$ the shift is $-(\sqrt2-1)^2$ and both roots are $\sqrt2$, so the parameter passes the adjoint test. The [exclusion proof](RHPowersBoundary.lean) covers **all** prime words, including mixed ones. The coefficient $Z$ of the [radius identity](../trace-radius/RHRadiusPair.lean#L23) vanishes there. A zero trace would equate zero with a sum of a strictly positive $1+N(x)$ and a nonnegative remainder. The initial word has trace two. This also excludes a trace represented by a different name for the zero row.

These are results for internal finite traces. No transfer from analytic zeta zeros to the adjoint locus or to measured decay is proved.

## Verification

The [replay log](../verification/trace-powers/replay.txt) and [totals](../verification/trace-powers/totals.json) cover 17,349 declarations and 95 additional kernel-generated recursors. The 23 new modules contain 55 theorems and four definitions. All 59 declarations report empty axiom lists.

The kernel verified recording and recovery for all 13,874 theorem statements. The [full statement inventory](../verification/trace-powers/theorems.tsv.gz) retains the hypotheses of every theorem. The [scope counts](../verification/trace-powers/scope.tsv) distinguish the combined replay, the closed example, the general result and the new files. The [dependency routes](../verification/trace-powers/routes.tsv) show a shortest path to each new declaration. The [local statements](../verification/trace-powers/hypotheses.tsv) give their precise types.

Of the 13,874 theorem types, 217 have no outer arguments, 1,260 have parameters without outer proposition hypotheses, and 12,397 have at least one outer proposition hypothesis. These are counts of statement forms. A single hypothesis can contain a conjunction, and a closed theorem can assert a conditional. The general result uses 2,894 theorems. The closed example uses 3,569, including the general result.

The checker first replays the proof terms in an empty Lean kernel at trust level zero. It then uses the writing rule on each whole theorem. [The readback check](Readback.lean.inc) specializes each record to the exhibited solution and asks that kernel for a proof of the original type. It rejects both a corrupted entry proof and a deliberately changed result type. This includes the rules for writing and reading records. The original proofs precede these checks. Reading back a theorem of the form $P\to Q$ recovers the implication, and a separate proof of $P$ is still required to infer $Q$.

The formal claim is relative to Lean's kernel rules. The replay excludes axiom declarations, Mathlib dependencies and proof placeholders. It does not derive Lean's rules from the geometry, certify every file in the repository, or establish that the shorter English principle entails the two formal return equalities.

To check the saved evidence and run the independent finite tests from the package root, use

```sh
python3 -B trace-powers/replay_powers.py --inventory
python3 -B trace-powers/routes.py --inventory
python3 -B trace-powers/test_powers.py
```

The tests compare integer polynomials up to exponent 32 for norms 2, 5, 9 and 13, evaluate 5,461 words at the endpoint in $\mathbb Z[\sqrt2]$, and check the precision inequality through $j=1024$. The general proofs use the recovered arithmetic.

For a fresh replay, prepare the [base build](../polarization/README.md) and run `python3 -B trace-powers/replay_powers.py`. One guarded Lean worker runs at a time with a 9,536 MiB limit. The replay writes to `.build/trace-powers-replay`. The route report uses the saved ledger in `verification/trace-powers`.
