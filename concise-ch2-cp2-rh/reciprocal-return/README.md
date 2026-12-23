# The reciprocal return and the arithmetic weights

The [first-reader guide](../../v2/output/datum-return-review.md) explains the
datum and gives a worked example. The [review packet](../../v2/output/datum-return-review.zip)
includes the sources needed to check the saved records offline.

For each positive input $n$, the arithmetic graph has a unique view that
takes every parent to its first successor. This is exactly the test $T$
for which the return at $n$ gives $Q$. Even if the two successors are left
unordered, exactly one witness reproducing the initial weight sends that
weight to either successor. For internal counts $k,j$ the weights are

$$
W_{k,j}(n)=n^{-2}(1/n)^k(1-1/n)^j .
$$

Here $e$ is any admissible unit. Equalities of scalar values mean agreement
of rows. Equalities of views mean agreement at every entry.

## Where the contact comes from

Write $RS$ for reading through $R$ into $S$. The original relation $Q$
acts as the identity. Let $U$ be any witness reproducing the row $n$.
The second return requires

$$
S(n,a)\ \Longleftrightarrow\ (USU)(e,a)
$$

for **every** admissible test $S$ and every scalar column $a$. The input
need only be a scalar with an inhabited row for the following argument.

As $S$ varies, $USU$ runs through every admissible view exactly once.
Indeed, admissible views commute and have inverses. For any target $R$,
the test $R(U^2)^{-1}$ has result $R$. In particular there is a test $T$
with $UTU=Q$. The required equality at $a=e$ gives

$$
T(n,e)\ \Longleftrightarrow\ (UTU)(e,e)
\ \Longleftrightarrow\ Q(e,e).
$$

Conversely, if $T(n,e)$ holds, the two admissible views $UTU$ and $Q$
share the positive entry $(e,e)$. The original return laws make such views
identical. The same argument at $(n,e)$ gives uniqueness of $T$ across
all witnesses $U$. This proof precedes the arithmetic interpretation.

## What the contact fixes

Since $n$ is on the unit axis, its image under $T$ is on that axis too.
Sharing a contact at $e$ with the unit forces its image row to equal $e$.
Thus the first image of $e$ under $T$ is $u=1/n$. When $T$ itself is used
as the repeated witness, the resulting scalar is $h=u^2$.

## How the arithmetic reading identifies the test

Let $t$ be a parent and $x,y$ its two successors. The predecessor $p$
satisfies $p+e=n$. Conservation and the predecessor comparison give

$$
x+y=t,\qquad px=y,\qquad nx=(p+e)x=t .
$$

This calculation does not use the starting weight. The composed action
$U^2$ acts by multiplication by $n$. Admissible views commute, so every test $S$
satisfies
$$
S(t,a)\ \Longleftrightarrow\ (USU)(x,a).
$$
If $S(t,\cdot)$ and $Q(x,\cdot)$ share even one positive entry, then
$USU$ and $Q$ share it at row $x$ and hence agree everywhere. Conversely,
$USU=Q$ gives agreement on the entire child row. At a blank child every
view agrees, so this step alone carries no information. The actual graph
has a nonblank first child at its base for every positive input.

There is also a test that leaves the two children unordered. The two
witnesses reproducing $h=u^2$ act by $u$ and $-u$. At $t=h$ the former
sends $h$ to $x=uh$. The latter sends it to $-x$. It cannot reach $x$,
since $x$ is positive. If it reached $y$, then $x+y=0$, contradicting
$x+y=h$. Thus exactly one witness of $h$ reaches **either** child.
The datum supplies this witness. Reproduction of $h$ alone allows both.

At $n=3$ the children of $1/9$ are $1/27$ and $2/27$. The second
successor also determines a unique view, acting by $2/3$. It does not
return $Q$ at $3$. The other witness of the base acts by $-1/3$ and
reaches neither child.

## A check using the next input

Write $v=1/(n+1)$. Multiplying the successor equation by the reciprocals
gives $u-v=uv$. Both reciprocals are self-adjoint, so the mixed pairing is
exactly this gap. The coefficient $h$ above is equivalently the unique row
satisfying

$$
h B(v,p)=B(v,u)B(u,p) \quad\text{for every probe }p .
$$

At the unit probe, $hv=(u-v)u=u^2v$. The live row $v$ cancels. Conversely
linearity verifies all probes. Advancing the first and then the second
argument of the pairing multiplies the value by $1-v$ each time. Thus
$h_1=1$ and $h_{n+1}=(1-v)^2 h_n$.

## What determines the graph

At fixed $n$, put $b=1-u$. Reading the two complementary rows against the
same probe with sum $t$ gives children $ut$ and $bt$. Conversely, for
a split parent $t$, these children admit a common probe precisely when
$t$ lies on the scalar axis. This holds for the arithmetic graph.
See [RRProbeSplit](RRProbeSplit.lean#L65). The split equations say that
the children sum to $t$ and the second is $n-1$ times the first.
Induction on the two counts gives $u^k b^j h$
for any starting row $h$. When $h=u^2$, the resulting graph agrees with
the compact-table weights at the diagonal entry $(1+n^2)^3$.

The first successor determines the same test even for a graph starting
at $u^3$. Therefore the action alone cannot fix the scale. Among all
graphs with the prescribed split, the unique graph for which the same
view both implements the first successor and reproduces the base is the
one starting at $u^2$. The shifted graph has this property only at $n=1$.
This agreement of the two roles is proved for the existing arithmetic
weights. The bare return does not require it of an arbitrary evaluation.

## Proof guide

- [RRContact](RRContact.lean#L64) proves the permutation and [derives the contact](RRContact.lean#L103). [RRSigns](RRSigns.lean#L31) classifies all witnesses of the same coefficient.
- [RRAction](RRAction.lean#L52) proves the single-entry test and [the equivalence for all first successors](RRAction.lean#L101). [RREither](RREither.lean#L64) proves uniqueness with unordered children. [RRSecond](RRSecond.lean#L31) treats the other successor at three.
- [RRSelection](RRSelection.lean#L69) characterizes the scale by agreement of the two roles. [RRScale](RRScale.lean#L28) compares the two graphs.
- [RRView](RRView.lean#L32) defines the test in the original return language and proves existence, uniqueness and the converse.
- [RRInitial](RRInitial.lean) and [RRWeights](RRWeights.lean) construct the gap coefficient and graph. [RRDirect](RRDirect.lean#L115) gives the arithmetic theorem from the original input.
- [RRAlternative](RRAlternative.lean#L22) proves the distinction above. [RRComparison](RRComparison.lean) compares the graph with the earlier weights at the same compact diagonal.
- [RRReturn](RRReturn.lean#L66) collects the results for both faces, including the supporting cycle and directional comparisons. [RRModel](RRModel.lean) instantiates them on the existing closed example.

### Verification

The [index](../verification/reciprocal-return/theorems.tsv) marks the theorems
and definitions in the direct derivation with `direct`. The [audit](../verification/reciprocal-return/summary.json)
compares both public statements with the original three binder domains of
`polar_select` and checks its 3,266-declaration dependency closure. The direct
proof excludes `CutWeight`. The transfer proof excludes the initial weight,
the split formula, both weight graphs and the contact criterion. The general proofs add no host declarations or
axioms and do not use `Nat`. Only the closed example reaches the earlier
field construction using `Nat`, through `polar_closed`.

The [verification instructions](../verification/datum-return/README.md#verification) cover both
packages. The audit rejects any dependence of the full return on series
summation or located cuts.
