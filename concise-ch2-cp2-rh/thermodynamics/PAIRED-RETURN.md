# How the two tables produce the blank

Start with the unit row and read only two groups of cells. Use the compact table on all input pairs, and the partner table on all pairs of points in the open ball whose diagonals match compact input diagonals. Let $P$ denote this [paired evaluation](ThermalRemoveEmpty.lean#L23). It has no clause that retains inputs or inserts a blank. The [iteration](ThermalPairHistory.lean#L22) uses the recovered count.

The [result](ThermalPairedReturn.lean#L26) holds at every recovered unit. **The first evaluation misses the blank. The third produces it on the compact table.** Even the choice of the initial unit collection can be dropped for eventual production. Every nonempty input emits the unit, so four evaluations suffice from any such input. The three-step construction is verified in Lean. A separate algebraic argument below addresses minimality.

This is a result about actual emitted labels. For the logically earlier question of how to recover a blank row of the relation before constructing the two tables, see [the equivalent presentations of the datum](RETURN-LABELS.md).

## Why the blank appears

Write $e=1$ and $o=0$ in the recovered coordinates. Here $K$ is the compact table and $L$ the partner table. All identities are up to equality of rows. A star denotes the recovered adjoint.

1. **The two radii.** For an input of squared radius $s$, all points of the [matched sphere](ThermalPairShells.lean#L23) have squared radius $m$ with $m+t=1$ and $ts=m$. A perpendicular pair on that sphere prints the unit through $L$. At radius zero a repeated row works instead. Thus [any nonempty collection](ThermalPairBlank.lean#L34) gives the unit. Starting with the unit, the first image also contains $K(e,e)=8$. These two rows make the squared radii $h=1/2$ and $m=64/65$ available together.

2. **The two shifts.** Take the [recovered sixth-root pair](../RHSixUnit.lean#L25) $u,v$ with $u+v=uv=1$, $v^*=u$ and $v^3=-1$. Set
   $$
   p=v/2,\qquad A=1-p,\qquad B=A^{-1},\qquad q=1-B .
   $$
   The [adjoint identity](ThermalPairShift.lean#L23) is $A^*=vA$. Also $pp^*=1/4$ and $AA^*=3/4$. Since $Aq=-p$, the [second squared length](ThermalPairInputs.lean#L23) is $qq^*=1/3$. No orientation of the pair is prescribed. Either order works.

3. **The same input for both cells.** The [joint comparison](ThermalPairWindow.lean#L24) gives $pp^*<hm$ and $qq^*<hm$. Fix one point on the first sphere. For each desired pairing, [divide that point by the scalar](ThermalPairInterpolate.lean#L24) and take a contact on the second sphere. Multiplying back realizes the prescribed pairing. This produces two partner cells sharing their first argument.

4. **The two outputs.** Those cells [emit](ThermalPairInputs.lean#L58) $x=B^3$ and $y=A^3$. Their ordinary product is one. Their joint comparison uses the adjoint, giving
   $$
   xy^*=(BA^*)^3=v^3=-1,\qquad K(x,y)=(1+xy^*)^3=0.
   $$
   Thus [every name of the blank](ThermalPairBlank.lean#L52) occurs in the third image.

## Could the second evaluation already produce the blank?

Here is a separate algebraic argument. The Lean result proves production by the third evaluation. The exclusion of the second in this paragraph is **outside the Lean audit**.

By the [open ball property](ThermalContactCell.lean#L33), the partner table on matched inputs never emits the blank. Every first image label can be written as $a^{-3}$ with $|1-a|^2\leq 1/4$. Indeed, the compact cell gives $8$ with $a=1/2$. For the partner cells the two squared radii are $1/2$, so nonnegativity of the [Gram determinant](../RHFormBound.lean#L22) gives the inequality on the pairing $1-a$.

Suppose two such labels $a^{-3},b^{-3}$ give a blank compact reading. Then $h=ab^*$ satisfies $h^3=-1$. Thus $|h|^2=1$ and $|1+h|^2\leq 3$ by factoring $(h+1)(h^2-h+1)=0$. The two first-stage conditions give

$$
4|1-a|^2\leq 1,\qquad 4|a-h|^2=4|a|^2|1-b|^2\leq |a|^2 .
$$

Adding and completing the square gives

$$
0\leq |7a-4(1+h)|^2\leq 16|1+h|^2-49\leq -1 .
$$

This excludes an earlier compact blank. The contradiction uses both first-stage restrictions together with the cubic cancellation.

## What changes for the history

For the earlier [evaluation including contacts](CELL-REPLACEMENT.md), write $F$. On any input $U$ containing the unit, $F(U)$ is $P(U)$ together with the blank row. A blank input can only reprint the unit, which is already available. Consequently $P$ and $F$ [agree after three steps](ThermalPairLeast.lean#L50) on any such input. From the unit, the two histories [agree up to blank names at every step](ThermalPairHistory.lean#L49). Applying the three-step result to the intermediate collections gives full agreement from the third evaluation onward.

For the paired iteration alone, [old rows reappear](ThermalPairHistory.lean#L36) and [a new test succeeds](ThermalPairFresh.lean#L52) at every finite step. Even before the blank reappears, it contributes no positive entry. The [single-blank locations, fitted ratios, entropy intervals and energy changes](ThermalPairObserved.lean#L24) are therefore recovered on the same observations.

Let $H$ be the [union of all reached rows](ThermalPairUnion.lean#L25). The theorem gives a description with no chosen starting row. Every nonempty collection $W$ satisfying $P(W)\subseteq W$ contains $H$. Indeed $W$ must contain the unit and then the blank, so it contains every stage of the former retention construction. Also $P(H)\subseteq H$, and $P(H)$ is itself nonempty and closed by monotonicity. Applying the least property to $P(H)$ gives [exact equality](ThermalPairLeast.lean#L24).

$$
P(H)=H.
$$

This is the **least nonempty fixed collection** for this evaluation. [Finite returns and contact energy](FINITE-RETURNS.md) shows that uniqueness is equivalent to the recovered counts exceeding every positive scalar. A fixed collection of labels need not realize the original geometry as a state. These distinctions matter when asking whether successive evaluations are physical evolution. See the [saturation tests](SATURATION.md).

The [closed witness](ThermalPairedModel.lean#L23) exhibits both the first omission and third recovery on the same solution. An [exact arithmetic check](test_thermal.py#L1490) verifies both choices of the sixth-root pair.
