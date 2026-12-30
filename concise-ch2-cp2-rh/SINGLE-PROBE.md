# What one probe recovers

Let $Q(k,t)$ mean that the row $k$ has contact with the column $t$. The [equation in Lean](axisread/RHAxisReadClosure.lean#L21) asks for equality of the original answers with those obtained by a particular evaluation. The same point $x$ now serves as the start of the displacement test and the input of the reading test. The test of opposite readings only runs on a self-contacting row.

[The previous equation](POINT-RETURN.md) used two independent points for those jobs and named an additional projection. [Equivalence](axisread/RHAxisReadMotion.lean#L88) preserves the class of nonempty solutions. This reduction adds no mathematical definitions. The choice of evaluation remains substantive.

## The short equation

Use [directions and agreement](Directions.lean#L11) from (4) and (5). Let $A_k$ be the set of names with the same row as $k$ or with no contact in common with $k$. Agreement at $k$ means that all columns in $A_k$ give the same answers. A blank $o$ has no contacts.

Two comparisons suffice to state the tests.

* Write $(x,k)\sim(d,o)$ for [PairLink](recenter/RHRecenterLink.lean#L21). Two ordered pairs agree on every predicate unchanged by a [joint projection](pointlaw/RHPointLawTests.lean#L19). A joint projection uses two inputs agreeing transversely and projects them onto one direction using the same test. There is no chosen displacement operation.
* Write $[x,y]=[u,v]$ for [Match](RHRepeatReading.lean#L19). Consider all pairs of changes $H,G$ covering their inputs and outputs, keeping points on all their directions and preserving and reflecting the whole contact table together. If $H$ sends $x,u$ to $i,j$, require $Q(i,y)\leftrightarrow Q(j,v)$. Changes are relations, so this applies even with repeated names. The identity pair is included.

For every $x,k,t$, require

$$
 Q(k,t)\quad\Longleftrightarrow\quad
 \exists o,d,z\quad
 o\text{ blank},\quad(x,k)\sim(d,o)\sim(x,z),\quad Q(t,z),\quad W(z,x).
$$

Here $W$ is just notation in this guide. The Lean theorem spells it out. If $Q(z,z)$ holds, apply both checks below.

1. If $x\in A_z$, then $x$ is blank or there is a paired change whose first component sends $z$ to an $i$ contacting $x$.
2. There are $u\in A_z$ and a point $v$ such that $[u,z]=[z,v]$. For every paired change sending $z,x$ to $i,j$ respectively, require $[i,j]=[v,u]$.

Only $u$ must lie on the direction. The [replacement proof](axisread/RHAxisReadOpposite.lean#L49) constructs an aligned opposite $b$ that works simultaneously for all the comparisons. It does so by pulling $z$ back through the partner of a change reaching $u$. The original $v$ may be off the direction.

For a simple check, take $z=(1,0)$, $u=(3,0)$, $v=(3,4)$ and $x=(9,7)$ with the real dot product. We have $u\cdot z=z\cdot v=3$ and $v\cdot u=z\cdot x=9$. Replacing $v$ by $(3,0)$ preserves both readings, although the two points disagree on $(0,1)$. This illustrates the substitution alone.

## What Lean proves

* [Symmetry and cancellation](axisread/RHAxisReadReverse.lean#L31) use only the projection part. Even an arbitrary test $W$ yields these conclusions. [The precise equivalence](axisread/RHAxisReadBoundary.lean#L21) describes what is possible if $W$ is allowed to vary.
* [The two outputs and restricted agreement](axisread/RHAxisReadMotion.lean#L20) follow from the equation with one positive contact. The proof first derives the two readings, then calls the earlier forward motion argument. [The stronger result](axisread/RHAxisReadMotion.lean#L56) identifies the displacement as addition by the unit, gives the inverse turn and proves agreement in both directions for all inputs.
* [The point version](axisread/RHAxisReadMotion.lean#L35) quantifies only over points. It retains the stability test on three projections. A single application at the unit itself gives [path coverage](axisread/RHAxisReadRoute.lean#L63). For the opposite readings it suffices to test one contact $Q(b,c)$, direction membership and paths. [Both directions](axisread/RHAxisReadWitness.lean#L90) hold even for the empty table.
* [Selection](axisread/RHAxisReadSelection.lean#L38) fixes the two graphs at every unit by $a=b(1+z)^3$. [The main theorem](axisread/RHAxisReadClosure.lean#L21) includes the [finite Gram bounds](SPECTRAL-BOUNDS.md) and [records](axisread/RHAxisReadRecord.lean#L22) the input conditions, motion laws, reconstruction and recording rule inside the selected solution.

## Starting with either face

For an output graph $F$, read the normalized contact relation $T$ by [ContactLevel](RHBareInput.lean#L22) on its links. The diagonal distinguishes the two presentations. The unit names are exactly those $i$ for which a row of $F$ is constant at $i$. [The recovery theorem](axisread/RHAxisReadRestore.lean#L22) proves that $T$ agrees with $Q$ at every entry and that the original equation holds for $T$. Both graphs are reconstructed from $F$ alone by ranging over its constant rows. Every such row works.

[Recognition of a proposed graph](axisread/RHAxisReadOne.lean#L32) has two parts. The normalized relation must satisfy the short equation. The proposed graph must agree everywhere with one of its two evaluations at a self-contact. This second comparison tests the actual proposed values. Equal directions alone do not certify their scale.

[Changing the reference](axisread/RHAxisReadFaces.lean#L49) leaves the normalized contact table unchanged. Equality of the two evaluations is asserted at the same unit. Across different units, [equality of both scalar graphs](anchor/RHAnchorCompare.lean#L72) requires agreement of the unit rows.

## Scope

The [equation alone](axisread/RHAxisReadContacts.lean#L22) says exactly that every contact is returned by a normalized solution and every such returned contact is present. It allows the [empty table](axisread/RHAxisReadContacts.lean#L52). A contact anywhere suffices to [obtain a unit](axisread/RHAxisReadContacts.lean#L65), and an [inhabited example](axisread/RHAxisReadClosure.lean#L97) exists with no hypotheses.

Equality $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ leaves the evaluation unspecified. The [four-coordinate example](axisread/RHAxisReadBoundary.lean#L58) preserves all Hermitian readings under paired changes, satisfies the boxed point law and has a four-cycle. One joint projection nevertheless identifies two distinguishable rows. This violates the projection part for **every** possible endpoint test $W$. Varying that test alone cannot resolve the difference between the two formulations.

An empty axiom list certifies the dependencies of the stated theorem. Membership records a proved proposition. Neither removes the need to justify the choice of evaluation for the general implication.

## Verification

The [audit of the inputs](verification/axisread/criterion.tsv) follows the definitions used by each version of the equation. The [inventory](verification/axisread/inventory.tsv) lists 46 new theorems in 16 files and eight helpers generated for pattern matching. No new mathematical definition was introduced. All 46 axiom lists are empty. The input column lists proof binders in the full theorem type, including implications inside a universally quantified result when Lean flattens that result. For example, in the reading theorem the two anonymous proof binders after the equation are self-contact and alignment at the point being tested.

The [empty-kernel replay](verification/axisread/totals.json) checked 16,227 declarations with 89 generated recursors and recorded 12,993 complete theorem statements. It rejected a corrupted existence proof and an incorrect inventory translation. The peak sampled resident size was 1,841,312 KiB, using one Lean worker. The two new conditions agreed with the earlier point test on [all 531 relations](audit/test_axisread_examples.py) on zero to three labels. Only empty relations pass at those sizes.

The [manuscript inventory](verification/axisread/claims.tsv) is unchanged. It links 191 of the 198 named assertions to internal work, including partial results and corrections. Seven remain unmapped. This package addresses the hypotheses and the relation between the two presentations.

Check the saved evidence without launching Lean from the package root.

~~~sh
python3 -B audit/check_axisread.py --inventory
python3 -B audit/test_axisread.py
python3 -B audit/test_axisread_examples.py
~~~

Omitting `--inventory` from the first command repeats the serial kernel replay.
