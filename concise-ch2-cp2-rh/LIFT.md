# How much of (4) and (5) has to return?

Write $x\sim y$ when the complete rows of $x$ and $y$ agree. The [original two formulas](Directions.lean#L11) are unchanged.

$$
x\in A_k\ \Longleftrightarrow\
x\sim k\ \lor\ \neg\exists t\,\bigl(Q(k,t)\land Q(x,t)\bigr).
\tag{4}
$$

$$
x\equiv_k y\ \Longleftrightarrow\
\forall t\in A_k,\quad Q(x,t)\leftrightarrow Q(y,t).
\tag{5}
$$

The two formulas make sense for any relation. They [recover row equality](Directions.lean#L17) by taking all the directions together. The further question is whether a point can be recovered **in its own direction**.

$$
x\sim k\quad\Longleftrightarrow\quad x\in A_k\ \land\ x\equiv_k k.
\tag{7}
$$

**The new reduction is to one column.** With the other tests below fixed, it suffices to require (7) only when $Q(k,e)$ holds. [The proof](RHLiftCriterion.lean#L81) then gives (7) everywhere. Equivalently, we can ask for just one contact on each of those directions.

$$
\boxed{\displaystyle Q(k,e)\ \Longrightarrow\ \exists t\in A_k,\quad Q(k,t).}
\tag{8}
$$

No value of $t$ is specified. In English, **a point that contacts the unit must still make contact when read in its own direction**. The forward argument [only rules out total silence](RHLiftColumn.lean#L60). It recovers actual witnesses later, without invoking excluded middle or a choice function.

## The other tests still in use

The [full Lean equivalence](RHLiftCriterion.lean#L49) characterizes the earlier solution on the face whose mark contacts itself. Here is every condition it uses alongside (8).

1. $Q$ is symmetric and $Q(e,e)$ holds.
2. The unit direction returns under two applications of the same paired change, with blank rows included.
3. A perpendicular motion $R$ exists, with a point $f$ carried to $e$. It is total, onto, preserves and reflects every contact, and carries a point to a row silent on that point's direction.
4. For that same $f$, agreement in (5) returns exactly under the local construction described below.

These are mathematical restrictions. Their derivation from the short statement $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ alone remains open. The equivalence does not establish minimality.

### What returns in (4)

Let $O$ denote the points with no contacts. In a [paired change](RHRepeatReading.lean#L15), both relations $H,G$ are total and onto, each respects membership in every direction, and $H(x,u)$ and $G(y,v)$ imply $Q(x,y)\leftrightarrow Q(u,v)$. The test is

$$
A_e=O\ \cup\
\{a\mid \exists H,G,u,\quad \operatorname{Paired}(H,G)
\land H(e,u)\land H(u,a)\}.
$$

The same $H$ must act twice. [This equality is equivalent](RHLiftSquare.lean#L49) to reproducing the reference comparisons under symmetry, self-contact and the existence of a point outside $A_e$. The perpendicular motion supplies the last fact. [Interchanging the two changes at a unit contact](RHLiftSquare.lean#L23) avoids assuming a general commutative law.

### What returns in (5)

Write $S(x,u)$ for the existing [local construction](RHLocalUnit.lean#L53). Its [diagram](RHLocalAnchor.lean#L23) uses $Q$, (4) and (5). To obtain a candidate $u$ from $x$, find a common contact $d$ of $e,f$ and witnesses $a,b,c,w$ satisfying

$$
\begin{aligned}
&a,w\in A_e,\qquad b\in A_f,\qquad Q(c,e),\\
&x\equiv_e a,\qquad a\equiv_d b,\qquad b\equiv_f c,\qquad w\equiv_d c,\\
&u\equiv_e w,\qquad u\equiv_f x.
\end{aligned}
$$

There may initially be no answer or several answers. Test the equality

$$
x\equiv_k y
\quad\Longleftrightarrow\quad
\exists u\,\bigl(S(x,u)\land
    \forall v\, (S(y,v)\Rightarrow u\equiv_k v)\bigr).
$$

Setting $y=x$ forces an answer and makes all answers agree on that direction. [Thus the equality amounts exactly to](RHLiftEquality.lean#L22) availability at every input together with preservation and reflection of (5) for any two outputs. This is stronger than the earlier one-way implication. In particular, the requirement to exhibit a common contact has moved into the availability of a local output. The full family of positive witnesses [follows later](RHLiftCriterion.lean#L95).

## Proof order

**Before testing (8)**, suppose two inputs agree in directions $e$ and $f$. They admit the very same local output, since the diagram consults its input only through those two readings. Reflecting agreement at that output in every direction [recovers the whole row](RHLiftSeparation.lean#L22). This is the short argument for separation by two directions.

The diagram [supplies projection at the unit](RHLiftRecovery.lean#L22). The perpendicular motion [supplies the second projection](RHLiftSeparation.lean#L47). The [forward changes](RHLiftTravel.lean#L76) carry any point of $A_e$ to any other via a blank. At a point $k$ contacting $e$, first match the transverse reading of $y$ by a row silent at $k$. Then move its first reading onto the first reading of $y$. The blank moves to a point of $A_e$ with the requested reading at $k$. [This constructs a representative](RHLiftProxy.lean#L58) before an answer at the cell $(k,y)$ has been assumed.

The two axes now [decide whether a successful paired test exists](RHLiftDetect.lean#L65). A successful test [constructs an answer](RHLiftContact.lean#L49). If they all fail, a blank is an answer. The previous [opposite readings for every pair](RHLiftColumn.lean#L22) follow. The proof of this step uses neither the previous global projection theorem nor the older construction of a representative at a contact.

**With (8)**, a blank diagonal answer at any point contacting $e$ would make the whole direction silent. This contradiction [forces the four-cycle](RHLiftColumn.lean#L39). The same argument recovers the earlier geometry. [Every point now projects onto every direction](RHLiftCriterion.lean#L66), and the [contact equality (6)](POINT.md) follows. Conversely, (6) with first input $e$ [implies (8)](RHLiftCriterion.lean#L22).

There is a second proof if universal projection is already available. It uses a [weaker, one-way comparison](RHLiftReturn.lean#L46) to supply every reading. The audit keeps that argument separate from the proof starting with the unit column.

## The two checks that distinguish the models

| Model | Unit direction returns after two changes | Contact in the unit column survives on its own direction | Local evaluation returns (5) |
| --- | --- | --- | --- |
| Constructed solution | Yes | Yes | Yes |
| Bilinear plane | Yes | No | Yes |
| Four coordinates | Yes | Yes | No |

In the [bilinear plane](RHLiftBoundary.lean#L26), $k=(1,i)$ contacts $e=(1,0)$ and is silent on $A_k$ because $1+i^2=0$. This shows that the column condition is independent of the other displayed tests. In [four coordinates](RHLiftBoundary.lean#L55) every choice of the perpendicular motion fails the local equality. For the displayed marks the [failure at the blank](RHLiftBoundary.lean#L76) already exhibits two distinguishable outputs.

## Proof audit

The [record on the same two tables](RHLiftClosure.lean#L57) includes every displayed condition, projection, the cycle and both kernel formulas. The [closed existence theorem](RHLiftClosure.lean#L92) uses the constructed example. Proving that an example satisfies the conditions and recording those proofs leaves open their necessity for an arbitrary instance of the short return principle.

The 15 modules add **57 theorems, zero definitions and zero inductive types**. The [inventory](verification/lift/inventory.tsv) lists every theorem's proposition inputs. The [kernel replay](verification/lift/totals.json) started from an empty environment at trust level zero and checked 6,975 declarations, including controls. Of these, 4,700 are in the dependency graph of the new results. It recorded 5,343 theorem statements. Both deliberately corrupted proofs were rejected. The checked dependencies contain no Mathlib declarations, axiom declarations or quotient primitives. Lean's type theory and kernel remain the foundation.

The [checker](audit/check_lift.py) separates the direct argument from the alternate proof, the converse, the examples and the record. The original slide argument uses projection at the unit after readings have been constructed. The checker rejects either of those older projection lemmas in the earlier construction of readings. Run `python3 -B audit/check_lift.py --inventory` to inspect saved results or `python3 -B audit/check_lift.py` for a serial kernel replay.
