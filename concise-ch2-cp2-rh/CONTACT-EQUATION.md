# Return of the contact table

**What the forward theorem assumes.** A binary relation $Q$ has a positive entry and satisfies the contact equation below. Every term in the equation is tested on $Q$. There is no preferred unit, pair of initial readings, displacement, perpendicular map, arithmetic or exponent in the input.

**What it proves.** [The boxed point law](contactlaw/RHContactLawPoint.lean#L63) follows. The proof finds a unit. At each unit it obtains [a displacement and a perpendicular output at every point](contactlaw/RHContactLawSelection.lean#L49). Displacement [preserves and reflects agreement in every direction](contactlaw/RHContactLawClosure.lean#L21). At each unit, [one cubic](contactlaw/RHContactLawSelection.lean#L83) determines both graphs.

**What still needs justification.** The equation specifies an evaluation. Lean proves it [equivalent to the previous return rules](contactlaw/RHContactLawSelection.lean#L19), and [necessary and sufficient for the normalized solutions](contactlaw/RHContactLawSelection.lean#L36). It does not show that the abstract equality $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ singles out this evaluation. Whether the intended meaning of evaluation supplies these tests remains open.

## The equation

Use [directions and directional agreement](Directions.lean#L11) from (4) and (5). A blank has no contacts. A live point has a contact. Write $x\sim y$ when their contact rows coincide.

* A [paired change](RHRepeatReading.lean#L15) consists of two total, onto relations $H,G$ on names. Both preserve and reflect membership in every direction. Together they preserve and reflect contacts, so $H(x,i)$ and $G(y,j)$ give $Q(x,y)\iff Q(i,j)$.
* $[x,y]=[p,q]$ means [matching comparisons](RHRepeatReading.lean#L19). Every allowed first component acting on $x,p$ gives identical contact answers against $y,q$ respectively.
* $(r,k)\simeq(d,o)$ means every predicate invariant under [joint projections](recenter/RHRecenterLink.lean#L21) agrees on these pairs. When the geometry has been recovered this is [equality of differences](recenter/RHRecenterDifference.lean#L73).
* Write $z\leadsto a$ when $a$ is blank or some paired change has $H(z,a)$. This asks for at most one action. No square root or repeated action is supplied.

For every start $r$, row $k$, column $t$ and test point $x$, require

$$
\begin{aligned}
 Q(k,t)\iff \exists o,d,z,a,u\quad
 &o\text{ blank},\quad (r,k)\simeq(d,o)\simeq(r,z),\quad Q(t,z),\\
 &z\leadsto a,\\
 &\forall (H,G)\text{ paired},\ \forall y\in A_z,\ \forall i,j,\quad
 H(y,i)\land G(x,j)\ \Rightarrow\ [i,j]=[y,a],\\
 &\forall v,\quad [u,z]=[z,v]\ \Rightarrow\ [v,u]=[z,a].
\end{aligned}
$$

The left side asks only whether the original contact holds. On the right the returned endpoint $z$ has to account for the reversed contact and the tests for a single representative $a$. The auxiliary input $u$ need not lie in $A_z$. The rule supplies no $v$. The demand on **every** possible $v$ is significant.

This is an equivalent change of presentation. Counting the single $\iff$ would understate the requirements on its right side. [The input audit](verification/contactlaw/criterion.tsv) traces every mathematical definition used directly or indirectly.

## Where the missing names come from

1. **Return to the original row.** [Changing the first link](contactlaw/RHContactLawReturn.lean#L21) shows that two linked endpoints at a common start have identical rows. A second return then gives [symmetry](contactlaw/RHContactLawReturn.lean#L43). [Transfer](contactlaw/RHContactLawReference.lean#L32) places the comparison at the original row $k$.
2. **Recover the reading.** With the identity change the comparison gives $x\equiv_k a$. To see why a live row cannot be read as a blank in its own direction, use a positive column of that row as the test point. This constructs [a contact in every direction containing the row](contactlaw/RHContactLawDirection.lean#L32). Consequently every aligned name is [blank or reachable](contactlaw/RHContactLawDirection.lean#L50).
3. **Remove the apparent freedom in $a$.** At any live $k$, [the projection theorem](contactlaw/RHContactLawPoint.lean#L42) constructs $a\in A_k$ and proves
   $$
   b\in A_k\quad\Longrightarrow\quad
   (x\equiv_k b\iff a\sim b).
   $$
   The result is unique as a row. Distinct names for the row are allowed. The [point theorem](contactlaw/RHContactLawPoint.lean#L63) also covers blanks and gives $x\sim k\iff x\in A_k\land x\equiv_k k$.
4. **Prove the opposite exists.** At a unit, apply the same equation to $u$. This gives an aligned $c$ with $[k,u]=[k,c]$. If $c$ is blank it can serve as its opposite. Otherwise pull $k$ back along the partner of a change taking $k$ to $c$. The [opposite theorem](contactlaw/RHContactLawOpposite.lean#L52) gives an aligned $v$ with $[u,k]=[c,k]=[k,v]$. The last line of the equation now applies. [One pair $c,v$ works for all changes](contactlaw/RHContactLawReading.lean#L34). This derives the old two initial readings and [both older return rules](contactlaw/RHContactLawReading.lean#L53).
5. **Check the converse.** In a previously admitted relation, choose $z=k$. The older laws give the projection. [Every opposite works](contactlaw/RHContactLawConverse.lean#L39), including an opposite outside the original direction. This proves [the reverse implication](contactlaw/RHContactLawConverse.lean#L47) independently of the forward motion argument.

[Existence](contactlaw/RHContactLawSelection.lean#L126) gives a witness without hypotheses. [Membership](contactlaw/RHContactLawSelection.lean#L65) records the equation and readback inside a solution. The witness proves existence of one relation. The membership argument applies to an already established solution.

## A boundary for equality alone

[The verified example](contactlaw/RHContactLawPoint.lean#L83) uses the all-positive relation on two names. Every simultaneous map preserves the entire table and the boxed point law holds. There is no perpendicular output because it would have to miss a direction containing the point itself. The equation fails because no blank endpoint exists. The example separates preservation under arbitrary simultaneous maps from the operation specified above. It makes no claim about a stronger evaluation that independently requires more structure.

## A consequence for three columns

The [three-column theorem](contactlaw/RHContactLawFactor.lean#L22) works over the recovered axis for arbitrary columns $A,B,C$. No positivity or Hermitian condition is used. Suppose $A_1$ and the leading minor $D=A_1B_2-A_2B_1$ are nonzero. The first two residuals after adjoining columns are determined by

$$
\ell A_1=B_1,\qquad s=B_2-\ell A_2,\qquad
[A\ B\ E_3] Z=C,\qquad t=Z_3,\quad E_3=(0,0,1).
$$

The last system is solved by the [adjugate construction](contactlaw/RHContactLawSolve.lean#L23). Its first two equations eliminate the leading block. The final coordinate $t$ is independent of which representative solves the system. [Cofactor contraction](contactlaw/RHContactLawResidual.lean#L48) gives

$$
D=A_1s,\qquad\det[A\ B\ C]=D\,t=A_1s\,t.
$$

If $B_2$ and $C_3$ are also nonzero, [the normalized formula](contactlaw/RHContactLawNormalize.lean#L23) follows, including when the full determinant vanishes.

$$
\frac{\det[A\ B\ C]}{A_1B_2C_3}=\frac{s}{B_2}\frac{t}{C_3}.
$$

[Membership in the two selected graphs](contactlaw/RHContactLawClosure.lean#L46) uses the same contact equation as the motion proof. [Manuscript assertion 230](verification/contactlaw/comparisons.tsv) is marked **partial** because the proof is for three columns. The induction over all finite matrix sizes remains open.

## Verification

[The independent tests](audit/test_contactlaw_examples.py) compare the two return criteria on all 531 binary relations of size at most three. These tiny tables cannot establish existence. That is the role of the Lean witness. The same tests compare both Schur formulas with the six-term signed determinant expansion over entries from $\{-1,0,1\}$. Of the 8,748 matrices with both required pivots nonzero, 2,468 have determinant zero and 4,536 admit the normalized comparison.

[The theorem inventory](verification/contactlaw/inventory.tsv) lists 38 new theorems, two generated pattern matches and no new mathematical definitions. All 38 axiom lists are empty. [The joint replay](verification/contactlaw/totals.json) checked 16,072 declarations with 89 generated recursors and 12,856 complete theorem statements. It rejected a corrupted existence proof and an incorrect inventory translation.

[The dependency audit](audit/check_contactlaw.py) distinguishes the forward proof of the two outputs and restricted agreement from the stronger result about every direction. The forward proof does not call a solution, the converse, membership or intrinsic addition. The stronger identification with addition uses the solution constructed from that proof. The point law and projection need neither route. The [manuscript inventory](verification/contactlaw/claims.tsv) links 187 of 198 assertions to internal work, including partial results and corrections. Eleven are unmapped.

Check saved evidence without starting Lean from the package root.

~~~sh
python3 -B audit/check_contactlaw.py --inventory
python3 -B audit/test_contactlaw.py
python3 -B audit/test_contactlaw_examples.py
~~~
