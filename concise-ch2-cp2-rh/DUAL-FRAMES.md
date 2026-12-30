# Dual frames and packet stability

Two branches start at the same [table criterion](TABLE.md). The [dual-frame proof](biorthogonal/RHBiClosure.lean#L51) starts directly at the three tests on the normalized relation. The [joint theorem](stability/RHStabilityClosure.lean#L35) uses the exact marked input of the preceding selection theorem, including its sign and naming conditions. It records the results together on the selected kernels with a common origin. Neither branch changes the input definition.

## What the proof establishes

| Manuscript item | Internal result | Scope |
|---|---|---|
| 220, dual frame realization | The dual frame exists, has the inverse Gram matrix, and is given by the conjugated inverse columns. | Arbitrary finite independent packets with nondegenerate span. The proof establishes nondegeneracy on the compact and interior domains below. |
| 200, projective invariance of stability | The normalized compact quadratic form is positive semidefinite. The noncompact residual diagonal, closed triple values and cross-ratio comparisons are preserved. | Partial. The proof covers the internal affine charts and admissible changes of homogeneous representative. A comparison of the representation labels and coverage of external projective spaces are still open. |
| 298, locality of stability conditions | Triple and quadruple comparisons restrict. Triviality of the product of all determinant characters can fail on a subset. | Correction under the product interpretation. The labelwise version and a complementary-subset criterion are proved. |

These are internal comparisons to the indexed source. The [ledger](verification/frames/claims.tsv) preserves the separate exact-source status of every item.

## Constructing the inverse

Take a packet of homogeneous vectors $z_i$ with a finite enumeration, and write $A_{ij}=h(z_i,z_j)$, with $h$ linear in its first argument. Independence means [each vector lies outside the span of the others](biorthogonal/RHBiSpan.lean#L25). A vector in the radical is in the span and pairs to zero with every vector there. On the compact face anisotropy makes the radical zero. On the other face [one positive direction anywhere in the span suffices](biorthogonal/RHBiLaws.lean#L77). The internal form is positive on interior representatives, reversing the sign convention of a negative-line model.

To construct the dual to $z_i$, [delete label $i$ and separate $z_i$ from the remaining span](biorthogonal/RHBiSeparate.lean#L88). When no constraints remain, a nonzero vector must have a nonzero reading on some packet vector. [Normalize that reading to one](biorthogonal/RHBiWitness.lean#L45). This also works for a vector whose self-reading is zero.

For the [induction step](biorthogonal/RHBiSeparate.lean#L24), suppose the last constraint comes from $z_j$. First separate $z_j$ from the earlier constraints by a vector $N$ with $h(N,z_j)=1$. Subtract $h(U,N)z_j$ from the target $U$. The result $V$ still lies outside the earlier span and has $h(V,N)=0$. Find a probe $C$ for $V$ by induction, then subtract $h(C,z_j)N$ from $C$. This meets the last constraint and keeps the reading on $V$ equal to one. The proof allows degenerate intermediate spans.

The [resulting dual](biorthogonal/RHBiUnique.lean#L32) is unique up to row agreement. Now form $B_{ij}=h(z^i,z^j)$. Lean proves

$$
h(z_j,z^i)=\delta_{ji},\qquad BA=AB=I,\qquad
z^i=\sum_m \overline{B_{mi}}\,z_m.
$$

The calculation [expands each coordinate](biorthogonal/RHBiExpand.lean#L43), [evaluates both products](biorthogonal/RHBiFrame.lean#L57), and [proves the column formula](biorthogonal/RHBiFrame.lean#L36). At the normalized level the products attain the literal unit and blank, with scalar names compared by row agreement. On a separated axis the [entrywise equivalences](biorthogonal/RHBiProduct.lean#L61) use literal equality. No inverse matrix, choice of representatives, or equality oracle on the entire index type enters the construction.

The [example on three columns](biorthogonal/RHBiExample.lean#L24) takes $(e,o),(o,e),(o,f)$ in the recovered geometry on both faces. The [closed existence theorem](stability/RHStabilityClosure.lean#L59) uses the earlier constructed model. It contains both the membership certificate and the proposition obtained from it.

## Which stability tests survive?

A change of representative can change a normalized entry by a phase. The [transport theorem](stability/RHStabilityTransport.lean#L27) compares the closed products instead. It uses two projected changes of representatives, one for each face. In particular

$$
(G_-G_-^*)_{ii}=\sum_j |G_{-,ij}|^2.
$$

The [reverse edge](stability/RHStabilityResidual.lean) is the conjugate of the forward edge. A closed walk of length two therefore computes each summand, which [preserves every residual diagonal](stability/RHStabilityResidual.lean#L65). A walk of length three preserves the actual cyclic product. Any fixed comparison of the products, including one restricted to nonzero products, transfers. [Compact positivity](stability/RHStabilityCycles.lean#L27) follows from the cubic of the normalized homogeneous pairing.

For the product of determinant characters, take the two weights $+1,-1$. Their actions at the [same nonidentity sixth root](stability/RHStabilityWeight.lean#L64) cancel. Neither weight acts trivially. The [enumerated union](stability/RHStabilityUnion.lean#L24) has trivial total character and a proper singleton with nontrivial character. This is a statement about the internal character calculation. It does not assert that every weight assignment comes from an external representation.

* When the total is trivial, [a part is trivial exactly when its complement is](stability/RHStabilityWeight.lean#L28).
* [Every finite subpacket is trivial exactly when every label is](stability/RHStabilityWeight.lean#L38).
* [Triple and quadruple tests restrict](stability/RHStabilityCycles.lean#L78) because their labels still refer to the same entries. A sum over a row depends on the set of columns, so the restriction statement leaves it out.

## Verification and limits

The [inventory](verification/frames/inventory.tsv) records 56 new theorem statements, 11 mathematical definitions and one generated match helper. The definitions describe the packet, the operations being tested and the joint conclusions. The [entry checks](verification/frames/criterion.tsv) compare the inputs of the three new entry theorems to the previous ones. No new definition occurs in the input predicates. The [audit](audit/check_frames.py) checks that the dual construction has no dependency on the inverse, the solution or the existence model. It also checks that the character calculation has no dependency on the packet stability results.

The combined [ledger](verification/frames/totals.json) contains 15,892 declarations including 12,690 theorem statements with 89 generated recursors. All 56 new theorems report empty Lean axiom lists. The empty-kernel replay includes negative checks against a corrupted proof and a false inventory translation. The [three comparisons](verification/frames/comparisons.tsv) bring the count to 185 of 198 historical assertions with an internal comparison, including partial results and corrections. Thirteen remain unmapped. This count does not measure how many original statements have been proved exactly. Deriving the starting table tests from equality alone remains open.

To check the saved evidence and run the [separate arithmetic examples](audit/test_frames_examples.py), use

~~~sh
python3 -B audit/check_frames.py --inventory
python3 -B audit/test_frames.py
python3 -B audit/test_frames_examples.py
~~~

Omit `--inventory` for a fresh kernel replay. The checker uses a single Lean worker with a 9,536 MiB resident memory guard.
