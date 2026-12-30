# Review of the restrictive conjunctions

**No proof of [BUBSD](../bsd-general/BUClaim.lean#L26) was found.** The proof search was asking too much in two places. A pointwise identification demands more than existence of a chain. A reciprocal mean test imposes a cancellation in addition to smallness of one layer. Neither condition occurs as an extra premise in the locked theorem.

## Where the choices enter

[Exact return](../polarization/RHPolarSelection.lean#L46) selects both tables together at the same diagonal. The [projection](../bsd-block/BBImage.lean#L57) uses the compact label to read $x^3$ and the two reflected labels to read $y^2$. Their even sum is $2+6y^2$. The [rational point test](../bsd-block/BBSection.lean#L36) and [prime cell test](../bsd-block/BBSection.lean#L49) use the same discrepancy $x^3+Ax+B-y^2$. The frame, the short equation being examined and the question comparing line closure with signed growth are specifications of the problem. The table-selection theorem does not say these are the only observables one can ask about.

| Potential freedom | What the proofs force on the same input |
|---|---|
| Coefficient, label or prime order | [biv_project](../bsd-inversion/BIvMatch.lean#L22) uses the unit and the [prime equations](../bsd-block/BBUnique.lean#L17) together. Normalization excludes the zero solution. The predecessor at a repeated prime belongs to that direction. All normalized readings agree. |
| Choice of layer representative | [bo_replace](../bsd-order/BOThin.lean#L50) proves that every actual representative at the fixed depth has the same growth decision. [biv_joint](../bsd-inversion/BIvJoint.lean#L47) transports the joint readings. |
| Finite exceptions | [Finite omission](../bsd-omission/BEFinite.lean) preserves fading for each fixed finite change of the mask. The comparison in [broot_pair](selection/BRootMark.lean#L37) keeps the original mask. Its exceptional set applies to the point comparison and is fixed before quantifying over all $G$. |
| Splitting a square | [blong_transpose](BLongTranspose.lean#L65) partitions the original sum exactly. [blong_common](BLongCommon.lean#L20) determines its normalized discrepancy for every clearing. |
| Witnesses for a chain | [bv_pick and bv_forget](../bsd-removal/BVPick.lean#L25) retain and forget the signs of the very same chain. The [intermediate family test](../bsd-general/BUInterval.lean#L30) is equivalent to freedom over the old span. Neither introduces a new restriction. |
| Number of marks | [bk_supply](../bsd-growth/BKMarks.lean#L25) makes arbitrarily many distinct marks inside one free enlargement. [bsg_seed](../bsd-signal/BSgSeed.lean#L34) supplies such lists on the selected cubic. Every list in that conclusion also passes [blong_length](BLongRank.lean#L20) at its own depth. |

## The quantifier over points

At depth one the left side is $\exists x\,y,\ {\rm Point}(x,y)\land{\rm Free}(\varnothing,x)$. The right side is a statement about the unmarked coefficient at depth one. It takes neither $x$ nor $y$ as an argument.

If a pointwise converse were available for the marked count and the common growth test, it would accept the zero-ordinate point whenever it accepted the free contact point on the selected cubic. [broot_each](selection/BRootMark.lean#L70) rejects exactly this stronger statement. It does not reject a converse that **constructs some free point** given smallness. The second output of the grid scan distinguishes the two positions. Identifying them separately still does not tell us how the total grows.

At higher depths [bsg_build](../bsd-signal/BSgRank.lean#L34) keeps track of which proposed insertion changes which fitted list and of the preceding span at each step. This accounts for a restriction absent from a bare list length. The [rank theorem](../bsd-signal/BSgRank.lean#L55) can therefore avoid explicitly asking for a chain in the observation. Its proof still uses line closure and point-dependent comparisons.

## The extra cancellation

For a single signed row [brv_mean](../bsd-recovery/BRvMean.lean#L89) proves

$$\mathrm{BCnAverage}(G)\ \longleftrightarrow\
\mathrm{BOThin}(G)\ \land\ \mathrm{BCnZero}(G).$$

The extra condition asks for the signed sum of $T_G(d)/(d(d+1)(d+2))$ through $N$ to tend to zero. Using the average in place of a single growth test would leave this condition to justify. When the successor also passes, [bcn_descent](../bsd-center/BCnDescent.lean#L21) supplies it. This is why [blong_pair](BLongPair.lean#L22) compares **two** passes. An argument using only consecutive successes would also have to exclude a later success after a failed depth.

[blong_joint](BLongJoint.lean#L23) shows that even a nonzero change of residue can persist in an error term negligible at the scale of the original test, for every layer. In [blong_value](BLongDelta.lean#L22) the ordinary unweighted total is multiplied by the clearing. It disappears modulo $p$. A residue comparison alone gives no estimate of that total.

## Which joint statements could already settle this?

The [checked index](../verification/bsd-long/selection/review.txt#L48) groups 132 statements and definitions mentioning both independence and thinness through their types or defining bodies. Thirteen have no earlier joint dependency. The [earlier review](../bsd-magnitude/REVIEW.md#reading-the-conjunctions) describes these thirteen. The [ten theorem types mentioning BUBSD directly](../verification/bsd-long/selection/review.txt#L210) all put it on the left of an equivalence.

The [direct comparisons](../verification/bsd-long/selection/review.txt#L260) deserve a second look.

* [bsz_bridge](../bsd-saturation/BSzLaw.lean#L62) has the desired equality for a remaining row **inside** another equivalence with the goal. Its reverse implication starts by accepting the test for that remaining row.
* [bam_joint](../bsd-amplification/BAmJoint.lean#L57) gives, as one conjunct, an equivalence between fading and a bound on a progression. Projecting the conjunct gives that equivalence. Applying it still requires the bound.
* [bsim_test](../bsd-simultaneous/BSimTest.lean#L22) assumes a free point over the given old span and compares two ways to test growth. Its right side also requires a bound at every later admissible observation.
* [broot_each](selection/BRootMark.lean#L70) directly mentions both freedom and thinness. The negation scopes over the universal pointwise comparison. It cannot be used as a negation of the existential rank equality.

The [proof dependencies](../verification/bsd-long/selection/review.txt#L266) distinguish the supplied terms from those statement matches. For example the closure of [blong_pair](BLongPair.lean#L22) contains no independence test and the closure of [blong_rank](BLongRank.lean#L40) contains no thinness test. Their conjunction alone gives no implication between the two left sides.

## The original obligation

The [one-step theorem](../bsd-general/BUClaim.lean#L37) gives an exact checklist for every nonsingular member. Write $F$ for its original coefficient and $G=D^iF$.

1. Prove $T_F(N)=o(N^2)$ without any chosen point. The empty chain already exists. [Taking absolute values](../bsd-magnitude/README.md) before both scans fails this test.
2. Derive $T_{DG}(N)=o(N^2)$ from the existence of a free enlargement of a chain of length $i$.
3. Given this bound on $DG$, construct a chain of length $i$ with some free enlargement.

All three use the internal scans. No external identification is required to state or check them. None follows in the reviewed code from the common local counts. The [statement and dependency index](review_long.py) locates statements for manual inspection. It does not prove logical independence or rule out another derivation.
