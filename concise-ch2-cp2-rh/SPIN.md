# What does a point recover in its own direction?

**Proposed equality.** A point lies in the direction of $k$ and agrees with $k$ there exactly when the two admit a common result under the turn test.

$$
\boxed{(x\in A_k\ \land\ x\equiv_k k)
  \quad\Longleftrightarrow\quad
  \exists u,\ T(x,u)\land T(k,u).}
$$

The left side uses [equations (4) and (5)](Directions.lean#L11) verbatim. The right side tests one candidate $u$ at two inputs. The [full theorem](RHSpinPoint.lean#L142) characterizes existence of the earlier kernel pair on the face with $Q(e,e)$. The [forward implication suffices](RHSpinPoint.lean#L79) with the background conditions below. The proof recovers the converse at the same marks.

## How the equality works

1. **Set $x=k$.** The left side always holds. The forward implication [supplies an answer](RHSpinPoint.lean#L22) at each point. No function choosing all these answers is needed.
2. **Compare answers.** Under the conditions below, availability of answers [forces the turn test itself to be a motion](RHSpinCanonical.lean#L43). It preserves and reflects $Q$, takes $f$ to $e$ and has a predecessor at every point. For fixed marks, [any two compatible motions agree on output rows](RHSpinCanonical.lean#L62). Different names can stand for the same row.
3. **Test a blank.** A blank $o$ has no contacts, so it belongs to every $A_k$. If $k$ has no contacts in $A_k$, then $o\equiv_k k$. The displayed implication makes them share an output, which [forces their complete rows to agree](RHSpinPoint.lean#L32). In particular $k$ cannot contact $e$. This [rules out silence in the unit column](RHSpinPoint.lean#L64). The earlier [column argument](LIFT.md) now gives projection, the scalar cycle and the full recovery.
4. **Read in reverse.** A common output implies identical rows. Identical rows give both (4) and (5) at once. The [reverse implication](RHSpinPoint.lean#L49) uses no kernel solution.

## What is still required

Take a binary relation $Q$. Write $x\sim y$ for equality of its contact rows. Then $A_k$ contains the names sharing the row of $k$ and the names having no common contact with $k$. Agreement $x\equiv_k y$ restricts their rows to $A_k$. Write $D(k,x)$ when $x$ is [silent on that direction](RHSpinAxes.lean#L21), meaning $\forall t\in A_k,\ \neg Q(x,t)$.

Alongside the proposed equality the theorem requires all of the following.

* $Q$ is symmetric. The marks satisfy $Q(e,e)$, $Q(f,f)$ and $D(f,e)$. For a given $e$, the theorem requires some $f$ satisfying all the tests together.
* The direction $A_e$ contains exactly the blanks and endpoints reached from $e$ by applying the first member of a paired change twice.
* The same local unit step $S$ as in the [previous construction](LIFT.md) returns all directional agreements exactly.

$$
x\equiv_k y \quad\Longleftrightarrow\quad
\exists u,\ S(x,u)\land\forall v\, (S(y,v)\Rightarrow u\equiv_k v).
$$

The [diagram for $S$](RHLocalUnit.lean#L53) uses the same two marks. The [Lean equivalence](RHSpinPoint.lean#L142) displays all the quantifiers. Whether these restrictions follow from $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ alone remains open. No minimality claim is made.

## What the turn test says

A [paired change](RHRepeatReading.lean#L15) consists of two total, onto relations $H,G$ that each preserve membership in every direction in both directions. They jointly preserve and reflect $Q$. Write $(a,b)\simeq(c,d)$ when [every such first change](RHRepeatReading.lean#L19) applied to $a,c$ gives the same answers against $b,d$, respectively. The sole new definition is [TurnAt](RHSpinTest.lean#L23).

$$
\begin{aligned}
T(x,u)\quad\Longleftrightarrow\quad
 &D(x,u)\\
 &{}\land (D(e,u)\Rightarrow D(f,x))\\
 &{}\land \forall p,q,\quad
 (Q(p,f)\land Q(q,e)\land D(p,q))\\
 &\hspace{38mm}\Rightarrow (u,q)\simeq(p,x).
\end{aligned}
$$

This is a pointwise predicate with tests over the whole relation. It contains no unknown motion. Existence of answers is a substantive condition. The new equality imposes it through its diagonal.

## Why the second comparison follows

At $p=f,q=e$ the test gives $(u,e)\simeq(f,x)$. Let $j$ be any answer at $e$. The remaining comparison is $(u,j)\simeq(e,x)$. It might appear to require another condition.

Take a unit step from $f$ to $d$, and let $c$ answer at $d$. Then $d$ contacts both marks, $c$ contacts $e$, and the test at $d$ gives $(c,c)\simeq(d,d)$. The points $f,e$ agree in direction $d$. Their unit steps still agree there by (5) under evaluation. [Transporting this diagonal comparison](RHSpinDiagonal.lean#L77) to $c$ and [pulling it back](RHSpinCorner.lean#L22) through the unit step shows that $j$ contacts itself. This gives the remaining comparison [on the unit direction](RHSpinCorner.lean#L74). [Interchanging the two inputs](RHSpinJoint.lean#L51) extends it to every point. These steps precede the proof of a motion.

The proof [constructs a predecessor](RHSpinOnto.lean#L65) by specifying the two readings independently. Once the motion is available, [four applications return the starting row](RHSpinCanonical.lean#L75). More precisely, [one reverse step equals three forward steps](RHSpinCanonical.lean#L92), even for the original names.

$$
T(x,y)\quad\Longleftrightarrow\quad
\exists z,u,\ T(y,z)\land T(z,u)\land T(u,x).
$$

This allows shorter orbits. The separate scalar cycle includes a change of row after two steps.

## What can fail

The [bilinear plane](RHSpinBoundary.lean#L43) passes the other tests and has turn answers everywhere. A blank and a live point satisfy the left side of the proposed equality while having no common answer. Thus reflexivity alone would lose a real restriction. In [four coordinates](RHSpinBoundary.lean#L65), contact in the unit column and the two-step test hold. No choice of the other mark satisfies both exact evaluation by $S$ and availability of turn answers.

## Proof audit

The [solution record](RHSpinClosure.lean#L54) contains the proposed equality, the other tests, the unit-column condition, the recovered motion, the scalar cycle and both kernel formulas. The [existence theorem](RHSpinClosure.lean#L93) has no field or solution hypothesis. It uses the earlier constructed example. Recording the tests on that solution leaves their derivation from the primitive equality for an arbitrary state open.

The 18 new modules add **73 theorems, one definition and no inductive types**. The [inventory](verification/spin/inventory.tsv) lists proposition inputs separately from declarations. The [audit](verification/spin/totals.json) replayed 7,034 declarations, including controls, in an empty Lean kernel environment at trust level zero. Of these, 4,759 are reachable from the new results. It recorded 5,400 theorem statements. Both deliberately corrupted proofs were rejected. The replayed dependencies contain no axiom declarations, Mathlib declarations or quotient primitives. Lean's type theory and kernel remain the foundation.

The [checker](audit/check_spin.py) separates the motion proof, the converse, the recognition argument, recovery, the two comparison examples and the constructed solution. The forward proof uses neither the later self-recognition theorem nor the solved table. Run `python3 -B audit/check_spin.py --inventory` to check the saved results or `python3 -B audit/check_spin.py` for a serial kernel replay.
