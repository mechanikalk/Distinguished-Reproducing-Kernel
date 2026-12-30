# Recovering the blank-reading rule from the diagonal

**Lean now proves the local blank-reading test.** The [previous criterion](PROBE.md) supplied it explicitly and required some missing contact. The [new criterion](live/RHLiveCriterion.lean#L21) strengthens that last requirement to one live point missing itself. The two complete criteria are equivalent. A [six-point theorem](live/RHLiveClique.lean#L42) explains why deleting the local test while keeping just any missing contact fails.

The short principle remains exact equality of the comparison before and after evaluation. The following is a proved characterization of the geometric solution. Whether the short principle determines this evaluation remains open.

## The normalized statement

Fix a binary relation $Q$ and a proposed unit $e$. A point is live if its row has a contact. A blank has none. Use [directions and agreement](Directions.lean) from (4) and (5). The existence of a solution at a self-contacting mark is equivalent to the conjunction below.

1. The mark contacts itself, $Q(e,e)$.
2. Some live point misses itself, $\exists x,y,\ Q(x,y)\land\neg Q(x,x)$.
3. Every input at every live reference has a [returned representative](exact/RHExactCell.lean#L31). It agrees in the reference direction and reads the contact in reverse. A nonblank return also supplies the repeatable comparison described in [the exact return test](EXACT.md).
4. Any two inputs agree in some live direction. Only existence is required.
5. Both orders of evaluation admit exactly the same final readings at the unit.

To spell out the last clause, take any $f$ silent on the direction of $e$, any $d$ contacting both $e$ and $f$, and any $k$ contacting $e$. For the [intersection reading](diagonal/RHDiagCross.lean#L21) $C_k(a,b,z)$ require

$$
 C_k(a,b,z)\land C_d(e,a,u)
 \ \Longrightarrow\
 \bigl(C_k(u,b,v)\ \Longleftrightarrow\ C_d(e,z,v)\bigr).
$$

This is an equality of output sets. It makes no assumption that an output is unique. The proof constructs the references at which the comparison is used. The [input inventory](verification/live/criterion.tsv) expands the normalized hypothesis to nine definitions. Every quantified object inside those definitions is a point or a proof about points.

## How the conditions work together

**Use the diagonal.** [The first step](live/RHLiveInputs.lean#L21) finds a blank $o$ and a live reference silent at $e$. At $k=e$ with a blank second input, the reverse implication forces [unique output rows](live/RHLivePin.lean#L21) for $C_d(e,a,-)$. If a point contacting $e$ answers positively at every contact of $e$, separating its direction from $e$ would force every live point to contact itself. [The live point missing itself](live/RHLivePin.lean#L40) rules this out.

**Find an opposite.** Suppose $d$ contacts $e$ and a live silent $f$. A common reading of $d$ and $o$ cannot be silent at $e$, by [the preceding argument applied to the two orders](live/RHLivePin.lean#L65). Normalize the reference of that reading. Its second component produces a live $n$ with

$$
 C_d(e,n,o).
$$

[This construction](live/RHLiveOpposite.lean#L21) precedes selection. In the arithmetic recovered later, the equation reads $1+n=0$.

**Use the opposite to read zero.** Put $a=n$ and $u=o$ in the two-order equality. For a represented second input $b$, any $C_k(o,b,z)$ must then give [the same row as $b$](live/RHLiveOpposite.lean#L63). The proof needs an intermediate intersection only to refute a supposed difference between output rows. [Stability of equality along a direction](probe/RHProbeRows.lean#L21) makes this constructive.

**Recover the geometry.** The blank identity gives [the local test at the unit](live/RHLiveSilent.lean#L21). The silent points now form one direction. A common reading of $e$ and its silent reference must be positive, giving [an actual joint point](live/RHLiveSilent.lean#L51). Moving $e$ to its opposite gives [cancellation at zero](live/RHLiveCancel.lean#L22). This separates normalized silent rows and proves that [any two points silent at the same live reference are aligned](live/RHLiveDirection.lean#L36). For points off a common direction, their shared reading must therefore yield [a common contact](live/RHLiveDirection.lean#L77).

**Recover the motions.** [The forward theorem](live/RHLiveInputs.lean#L73) constructs both motion outputs and preservation of directional agreement before selection. [The later theorem](live/RHLiveCriterion.lean#L74) obtains the earlier blank test at every live reference and uniqueness of the common direction for unequal rows.

## What is recorded

[The marked equivalence](live/RHLiveCriterion.lean#L59) retains the archived sign and axis naming conventions. [Selection](live/RHLiveClosure.lean#L44) determines the ordered pair of tables at that unit. [The partner recovers all five normalized conditions](live/RHLiveClosure.lean#L21). [Existence](live/RHLiveClosure.lean#L89) gives a closed instance. This does not establish uniqueness of the underlying carrier or a preferred naming of points.

The [two-chart measurements](live/RHLiveMeasurements.lean#L24) follow from the same marked input. On the open ball write $C_x$ for the positive amplitude of the pairing with the origin and $p_x$ for the partner amplitude. [The radial product theorem](live/RHLiveMeasurements.lean#L53) gives a realizing point $z$ for any two depths, with

$$
 C_z=C_x C_y,\qquad C_z^3=C_x^3 C_y^3,\qquad p_z=p_x p_y,\qquad C_z^3p_z=1 .
$$

The coordinate product is associative and the origin has coordinate one. The coordinate is unique even if many points realize it. These are the multiplicative forms of [manuscript items 293 and 294](verification/live/radial.tsv). No identification with real logarithms or a geodesic distance is asserted.

## Checks and limitations

[Five finite examples](LIVE-EXAMPLES.md) test single-clause deletion. Two have no eligible joint reference and hence satisfy the composition equality vacuously. The examples leave open stronger connections between the clauses.

The [joint audit](verification/live/totals.json) replayed 15,440 declarations in an empty kernel environment and checked 12,277 complete theorem statements for recording. All 44 [new theorems](verification/live/inventory.tsv) report empty axiom lists. The only new generated declarations are two pattern matches. No definitions were added to the input. Recording a conditional statement preserves its hypotheses.

The [historical inventory](verification/live/claims.tsv) now has 172 of 198 named assertions with some internal comparison and 26 without. The mapped count includes partial results. It does not measure how many original statements have been proved verbatim.

From the package root run

```sh
python3 -B audit/check_live.py --inventory
python3 -B audit/test_live.py
python3 -B audit/test_live_inputs.py
python3 -B audit/test_clique.py
```

Omit `--inventory` to rerun the single-worker Lean replay with a 9,536 MiB resident memory guard.
