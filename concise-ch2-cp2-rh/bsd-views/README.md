# Which parts of the BSD comparison does the return fix?

[Start with the test](BViRead.lean#L23), then read [the joint conclusion](BViReturn.lean#L22). The growth side of the original question can be read at two successive returns of **one view**. The [full rank equality](../bsd-general/BUClaim.lean#L26) remains open.

## One input, one view

Fix a diagonal unit $e$ in the original relation $Q$. For each positive count $r$, [bvi_view](BViRead.lean#L34) supplies a view $T$ with

$$
T(e,a)\ \longleftrightarrow\ Q(r,a)\qquad\text{for every }a.
$$

Any admissible view with that first image agrees with $T$ at **every** entry. This uses [pencil_pin](../pencil/RHPencilPin.lean#L66). There is no choice of a second action on signed or blank rows. [bvi_action](BViRead.lean#L48) shows that the image of any $x$ is exactly $rx$ in the recovered arithmetic.

## What the return reads

The [existing return test](../reciprocal-return/RRView.lean#L27) asks for a scalar $n$ such that, for every admissible $S$ and scalar column $a$,

$$
S(n,a)\ \longleftrightarrow\ (TST)(e,a).
$$

Composition here is [ReadThrough](../profiles/RHViews.lean#L31). The [restricted-column theorem](../reciprocal-return/RRView.lean#L108) identifies $n$ with $r^2$. Now $TT$ has first image $n$. Use **that very composition** in the same test again. [bvi_twice](BViRead.lean#L61) proves the joint equivalence

$$
\operatorname{RRReads}(e,n,T)\ \land\ \operatorname{RRReads}(e,z,TT)
\quad\longleftrightarrow\quad
n=r^2\ \land\ z=n^2 .
$$

For example, first image $20$ gives index $400$ and bound $160000$. The outputs exist for each positive count. Their scalar values are fixed up to row agreement.

## Where the signed totals enter

Fix $A,B$ with nonzero mask and an actual layer $G$ at depth $i$ of the original [BUCoeff](../bsd-general/BULocal.lean#L26). For a positive magnification $m$, let $U$ be the unique view with first image $m$. At the returned index $n$, take the [double running sum](../bsd-order/BOScan.lean#L56) $v$ of $G$. Read $U$ at $v$ and check its image against the signed box of radius $z$.

[bvi_read](BViRead.lean#L77) proves this is precisely the test $m|v|\le r^4$ at $n=r^2$, with the very same cutoff on $r$. The [interval argument](../bsd-windows/README.md#what-must-be-checked-on-squares) proves that testing these indices for every magnification suffices for the original growth test on **all** indices. Thus [bvi_return](BViReturn.lean#L67) proves the equivalence with `BOFades` without a rank or growth assumption.

For $y^2=x^3+8$ and $i=0$, [the original scan](../bsd-windows/test_readings.py) gives $v=-6232$ at $n=400$. The view for $25$ reads $-155800$, inside the signed box of radius $160000$. One successful comparison has no implication for the eventual test.

## What the identification leaves open

The use of successive spans to define independence and of two running sums to define growth belongs to the specified question. Once those readings are fixed, the argument removes the apparent choice of sampling index, comparison radius and magnification action. It does not derive the growth of the signed totals from the rational points.

At depth zero the empty chain already exists. Even then the growth assertion needs, for every fixed $U$, a cutoff after which **every** positive count produces an image in the returned box. At positive depth the open assertion is that such bounds hold exactly when a chain exists over [successive spans](../bsd-general/BUChain.lean#L19). [The conjunction review](../bsd-windows/README.md#where-is-there-still-a-choice) traces the nearby conditional results.

## Verification

Run from `concise-ch2-cp2-rh`.

```sh
python3 -B bsd-views/check_views.py --build
python3 -B bsd-views/check_views.py --replay
python3 -B bsd-views/check_views.py --inventory
python3 -B bsd-views/test_views.py -v
```

The [checker](check_views.py) compares the original input binders and the inherited declarations with the two verified packages. It checks the entire proof closure of `rr_sign_square` against the reciprocal-return inventory. It also checks that [the definition of the test](BViRead.lean#L23) has no explicit product and that [the proof of the two returns](BViRead.lean#L61) is independent of BSD. The original arithmetic inside the signed scan and the counts remains in use. [bvi_model](BViModel.lean#L21) gives a closed instance.

The [fresh replay](../verification/bsd-views/replay.txt#L6003) rebuilt 1,488 Lean sources. The guard stopped two intermediate compilations after object write. The runner discarded their outputs and repeated both under the same guard. The empty kernel accepted 10,207 declarations and rejected a corrupted copy of `bvi_return`. The [general proof](../verification/bsd-views/summary.json) uses 6,955 declarations, including 5,565 theorems, without Lean natural numbers or the concrete field model. The three declarations that the reciprocal-return branch adds to the preceding BSD proof graph are [RRReads](../reciprocal-return/RRView.lean#L27), [rr_sign_full](../reciprocal-return/RRView.lean#L90) and [rr_sign_square](../reciprocal-return/RRView.lean#L108).
