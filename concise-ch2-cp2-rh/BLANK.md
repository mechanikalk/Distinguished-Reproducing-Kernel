# What equation (5) says at the blank

**A point that looks blank in its own direction must be blank across the whole table.**

Let $o$ be a blank row, so $\forall t,\ \neg Q(o,t)$. The proposed check is

$$
\boxed{\displaystyle \forall k,\quad o\equiv_k k\ \Longleftrightarrow\ k\equiv_o o.}
\tag{9}
$$

The two sides compare the same points, with the direction of comparison interchanged. The [short Lean proof](RHBlankDirection.lean#L12) imports only [Directions](Directions.lean). It proves that for **any** relation with a blank row, (9) is equivalent to recovering every point from (4) and (5).

$$
\left(\forall k,x,\quad x\sim k\ \Longleftrightarrow\
x\in A_k\land x\equiv_k k\right)
\quad\Longleftrightarrow\quad (9).
$$

Here $x\sim k$ means that the two full rows agree. The result allows different names for a row. It needs no symmetry, arithmetic, marks, motion or kernel pair.

## Why a single row suffices

Since $o$ has no contacts, every point belongs to $A_o$. Thus $k\equiv_o o$ means the entire row of $k$ is blank. The opposite order, $o\equiv_k k$, only says that $k$ makes no contact in $A_k$. The substantive implication in (9) goes from this local fact to the whole row.

Suppose $x\in A_k$ and $x\equiv_k k$. By (4) their rows agree or they have no common contact. In the second case a contact of $k$ in $A_k$ would also be a contact of $x$ by (5). So $k$ looks blank in $A_k$. By (9), $k$ is blank everywhere. Then $A_k$ is universal and the agreement of $x$ with $k$ is already agreement everywhere.

Conversely $o\in A_k$ always. If $o\equiv_k k$, point recovery gives $o\sim k$. The converse direction of (9) follows from the definition of a blank.

There is a second proof when agreement is expressed through a common output of a relation $R$. The statement $\exists u,\ R(x,u)\land R(k,u)$ is symmetric in the inputs. [Representing just the two orders involving the blank](RHBlankDirection.lean#L33) suffices. This argument needs no rule for applying $R$ to other pairs.

## What the geometric proof adds

The [full equivalence](RHBlankCriterion.lean#L109) concerns the face whose unit $e$ contacts itself. With the geometric tests below, (9) characterizes the existence of the earlier kernel pair. In fact it suffices to test one blank and only $k$ with $Q(k,e)$. The [forward proof](RHBlankCriterion.lean#L71) uses only the implication from local to global blankness. When the geometric tests hold, [a blank already exists](RHBlankAccess.lean#L28).

The geometric tests are still mathematical restrictions. Here they are in full.

1. $Q$ is symmetric and $Q(e,e)$ holds.
2. $A_e$ consists exactly of the blanks and the endpoints of two applications of the same first member of a [paired change](RHRepeatReading.lean#L15) to $e$.
3. There is a mark $f$ with $Q(f,f)$ at which both of the following tests hold, with the same $e,f$ throughout.

**Unit step.** The [local diagram](RHLocalUnit.lean#L53) defines $S(x,u)$ using contacts and (4) and (5). Its evaluation must satisfy

$$
x\equiv_k y\ \Longleftrightarrow\
 \exists u,\ S(x,u)\land\forall v\,(S(y,v)\Rightarrow u\equiv_k v).
$$

**Perpendicular comparisons.** Write $D(k,x)$ for silence of $x$ on $A_k$, and $(a,b)\simeq(c,d)$ for equality of the [two cell readings](RHRepeatReading.lean#L19) under all paired changes. The sole new definition is [TestAt](RHBlankTest.lean#L23).

$$
\begin{aligned}
W(x,u)\ \Longleftrightarrow\ &D(x,u)\ \land\\
 &\forall p,q,\quad
 (Q(p,f)\land Q(q,e)\land D(p,q))
 \Rightarrow (u,q)\simeq(p,x).
\end{aligned}
$$

Every $x$ must have an answer $u$. If an answer is blank, its input must be blank. These requirements are [equivalent](RHBlankCriterion.lean#L23) to the following equation on the diagonal and in the order with $k$ blank.

$$
x\equiv_k k\quad\Longleftrightarrow\quad
\exists u,\ W(x,u)\land W(k,u).
$$

Including the other order with $x$ blank gives the [restricted test for the whole solution](RHBlankReturn.lean#L102). On those pairs $x\in A_k$ is automatic. The [earlier comparison on every pair](RHBlankPoint.lean#L57), including its (4) clause, follows.

## Which inputs have been discharged

Perpendicularity $D(f,e)$ of the marks and the implication $D(e,u)\Rightarrow D(f,x)$ for each answer were explicit in the [previous criterion](SPIN.md). Both now follow **before** (9) is used.

* The [unit step at the blank](RHBlankStep.lean#L35) produces a live output and a middle point $w$ with $Q(w,e)$ and $D(f,w)$. A paired change [carries the step to $w$](RHBlankStep.lean#L90) while preserving and reflecting the directional readings.
* If $e$ made contact in $A_f$, the [comparison across the two directions](RHBlankCross.lean#L61) would force every qualifying $q$ in the definition of $W$ to be silent on $A_f$. The two readings would identify its row with $w$. Then all the corresponding $p$ would have the row of $f$, and $w$ itself would admit the blank as an answer. [This contradicts its contact with $e$](RHBlankMarks.lean#L36).
* The [reflection of silence](RHBlankTest.lean#L91) follows because a missed live test on $A_f$ would itself admit the blank as an answer. The shorter and earlier tests [agree at each pair](RHBlankMarks.lean#L68).
* The relation $W$ [is a motion](RHBlankReturn.lean#L21), [returns (4) and (5)](RHBlankReturn.lean#L45), and [has inverse equal to its third power](RHBlankReturn.lean#L63). All three statements precede the check in (9).

## Two checks on the scope

| Relation | Geometric tests | Interchange with a blank |
| --- | --- | --- |
| [Constructed solution](RHBlankClosure.lean#L93) | Pass | Pass |
| [Bilinear plane](RHBlankBoundary.lean#L27) | Pass | Fail |
| [Four-coordinate example](RHBlankBoundary.lean#L65) | Fail together | Pass |

The bilinear example has a live $k$ with $Q(k,e)$ for which $o\equiv_k k$ holds and $k\equiv_o o$ fails. [No choice of output relation](RHBlankBoundary.lean#L51) can make the two orders agree on this table. The four-coordinate result concerns the conjunction of tests and makes no claim that each one fails individually.

## Proof audit

The [record](RHBlankClosure.lean#L24) stores the restricted tests, (9), point recovery, the full comparison, motion, inverse, scalar cycle and both kernel formulas on one solution. The [closed existence proof](RHBlankClosure.lean#L93) uses the constructed example with no supplied field. Proving that one solution records its inputs leaves open the derivation of the geometric tests and (9) from the primitive equality $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ alone.

The 11 modules add 52 theorems and one definition. The [inventory](verification/blank/inventory.tsv) shows the proposition inputs to each theorem. The [checker](audit/check_blank.py) pins the entire 29-declaration dependency graph for the two short interchange results. Separate checks exclude the later solution, chart and motion from the derivation of perpendicularity. The [kernel replay](verification/blank/totals.json) checked 7,089 declarations including controls in an empty Lean environment at trust level zero and recorded 5,445 theorem statements. The new results reach 4,814 declarations. Both deliberately corrupted proofs were rejected. The replayed dependencies contain no axiom declarations, Mathlib declarations or quotient primitives. Lean's type theory and kernel remain the foundation.

Use `python3 -B audit/check_blank.py --inventory` to inspect the saved results or `python3 -B audit/check_blank.py` for the guarded serial replay.
