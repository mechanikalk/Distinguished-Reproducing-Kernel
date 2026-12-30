# Recovering mixed comparisons from the diagonal

[Selection](RHPolarSelection.lean#L46) and [motion](RHPolarSelection.lean#L17) now use a return equation tested only on pairs in the **same unit direction**. Lean [checks the equivalence](RHPolarLocal.lean#L95) with the previous test for an arbitrary relation $Q$. This also gives the [same tables as the December 17 tests](../stable/RHStableReturn.lean#L133).

## The two equalities

Take one relation $Q$ with a positive entry. A unit satisfies $Q(e,e)$. A blank has no contacts. Directions $A_e$ and agreement $\equiv_e$ are [(4) and (5)](../Directions.lean#L8). Use the original [simultaneous projection, comparison family and composition](../profiles/RHViews.lean#L8).

1. For every $x,k,t$, return the entry through a pair ending at a blank.

$$
Q(k,t)\ \longleftrightarrow\
\exists o,d,z,\quad o\text{ blank},\quad (x,k)\simeq(d,o)\simeq(x,z),\quad Q(t,z).
$$

2. For every unit $e$ and every $x\in A_e$, there is a single $T\in\mathcal V(Q)\cup\{0\}$ such that

$$
S(x,a)\ \longleftrightarrow\ (T\star(S\star T))(e,a)
\qquad (S\in\mathcal V(Q),\ a\in A_e).
$$

Here $\mathcal V(Q)$ consists of the tables with the same collections of whole rows and columns in every direction. The separate case $0$ is the empty table. To evaluate $R\star S$, match a row of $R$ to an entire row of $Q$ and use that row's name in $S$.

The [previous directional version](../directional/README.md#what-is-required-of-the-table) allowed arbitrary $x$ in the second equality. This version restricts **both** $x$ and $a$ to $A_e$. The first equality still ranges over the whole table. Membership in $\mathcal V(Q)$ also uses the whole table.

The proof [recovers the input](RHPolarSelection.lean#L34) for every selected solution. The [existence theorem](RHPolarSelection.lean#L111) gives one solution with the input, the projection theorems and the recording rule all recorded together. The recording rule takes a proof of the proposition being recorded.

## What logical work remains?

The [weaker equations](../pencil/README.md#what-the-entry-equations-already-give) test individual positive entries. They do not supply a single table $T$ or an empty-table certificate in advance. With those equations and one contact, [Lean proves](RHPolarSelection.lean#L95)

$$
\boxed{\quad
\left(\forall x,\;(\exists t,\ Q(x,t))\lor\neg(\exists t,\ Q(x,t))\right)
\quad\longleftrightarrow\quad
\exists e,C,B,\ Q(e,e)\land\operatorname{rax\_solution}(Q,e,C,B).
\quad}
$$

The left side asks for a contact or a proof of absence for each row. It is a disjunction in Lean's proposition language. No algorithm searching an arbitrary domain is claimed. Classical excluded middle would supply the disjunction immediately. This development does not invoke it.

* Under the two equalities above, [the empty or admissible alternatives give this disjunction](RHPolarLocal.lean#L19). For a nonempty admissible table, the returned entry provides a contact. In the empty case the row is silent along its own direction. A simultaneous projection onto a covering axis then rules out any contact. The [axis coverage argument](../affine/RHAffineCover.lean#L59) extends classification to every row.
* With just the weaker equations and one contact, deriving this disjunction is open. It is equivalent to [the scalar unit law $ae=a$ on **every** unit axis](../affine/RHAffineReturn.lean#L59). Given that law, [all the projections follow](RHPolarReturn.lean#L50). The [previous one-axis result](../affine/RHAffineReturn.lean#L119) tested the law on **one** axis and required a projection there as well. The new proof does not show that the unit law at one reference alone suffices.

The shorter English requirement of exact reproduction still leaves the choice of evaluation to justify. The [four-point example](../checkpoint/RHMotionComparison.lean#L60) separates point recognition from the full test. It already fails the first equality, so it cannot decide the issue with the weaker equations.

## How the diagonal gives the mixed entry

Fix a unit $e$. Let $V(x,y)=z$ abbreviate the relation in the selected cubic

$$
z\in A_e,\qquad \forall R\in\mathcal V(Q),\quad R(y,x)\longleftrightarrow R(e,z).
$$

Here equality of outputs means equality of whole rows. The calculation below uses the [addition graph](../affine/README.md) and works with input and output relations throughout. The formulas use function notation for readability.

**1. Get the diagonal.** [Diagonal detection](RHPolarRead.lean#L54) says some admissible table contains $(x,x)$ exactly when $x$ has a contact. [Row classification gives $N(x)=V(x,x)$](RHPolarRead.lean#L85), with $N(x)$ blank exactly when $x$ is blank. For general $x,y$ the initial result is only $\neg\neg\exists z,\ V(x,y)=z$.

**2. Prove additivity where readings exist.** If two references share a test, [transfer both additions through its direction](RHPolarBridge.lean#L36). Otherwise [use a perpendicular reference](RHPolarBridge.lean#L65). For the other argument, take perpendicular units $e,f$. [Realize two scalar readings and their sum](RHPolarPair.lean#L52) at $e,f,e+f$ on one point. [Transpose, add, and transpose back](RHPolarPair.lean#L100). This proves the second addition law without assuming that transposition respects sums.

**3. Isolate the symmetric part.** The [cross term](RHPolarCross.lean#L28)

$$
H(x,y)=N(x+y)-N(x)-N(y)
$$

is available for all inputs. Whenever $z=V(x,y)$ and $w=V(y,x)$ are represented, $H(x,y)=z+w$.

**4. Separate the two orders.** A table $T$ acts on a row by matching its image to a row of $Q$. Its transpose $T^*$ also acts. [The two actions](RHPolarAction.lean#L32) satisfy $V(Tx,y)=Tz$ and $V(x,Ty)=T^*z$ whenever $V(x,y)=z$. Take a square root of the action taking $e$ to $-e$. If $Te$ and $T^*e$ agreed, $N(Te)=-e$ would cancel the squared norm of a perpendicular unit. [Anisotropy rules this out](RHPolarAction.lean#L71).

The difference $Te-T^*e$ therefore has a contact. [The proof constructs an invertible action $D$](RHPolarDifference.lean#L45) taking $e$ to this difference. Commutation with scalar actions gives $Dz=Tz-T^*z$ on the axis. Consequently

$$
T H(x,y)-H(x,Ty)=T(z+w)-(T^*z+Tw)=Dz.
$$

**5. Construct the output before using any hypothetical mixed readings.** [The proof](RHPolarDifference.lean#L79) forms

$$
z_0=D^{-1}\big(T H(x,y)-H(x,Ty)\big).
$$

Only diagonal readings and the recovered actions occur on the right. To verify this particular $z_0$, temporary witnesses $z,w$ suffice under double negation because [the matching condition is stable](RHPolarAxis.lean#L73). Cancellation identifies $z$ with $z_0$. Thus $V(x,y)$ exists for every pair, uniquely up to equality of rows. In particular [taking $y=e$](../affine/RHAffineMeasure.lean#L54) gives the required projection. The auxiliary choices do not change the resulting row.

## Verification

The [replay](../verification/polarization/replay.txt) checked 17,186 declarations and 95 additional recursors in an empty kernel. It rejected a deliberately corrupted version of the mixed comparison proof. The 45 new theorems have empty axiom lists. The source adds no definitions and imports no Mathlib. Lean generated ten auxiliary pattern matchers.

The [complete inventory](../verification/polarization/theorems.tsv.gz) contains 13,722 theorem statements including all 13,677 earlier statements with their dependencies unchanged. The [new inventory](../verification/polarization/hypotheses.tsv) displays each statement's outer arguments. The kernel checks recording the **entire** statement, including any hypotheses, by the solution's writing theorem.

The initial inventory check overlooked the final quantifier over units in two statements. The corrected checker verifies both the point and its self-contact and was run against the same kernel output. No Lean proof changed.

The [separate replays](../verification/polarization/totals.json) include the 185 theorems used to compute a mixed entry and the 1,041 used for motion. The checker excludes later selection or membership proofs from both. [Nineteen negative tests](test_evidence.py) include injecting selection into motion, omitting the support hypothesis, and removing the calculation of the invertible difference.

Check the saved results from the package root with

```sh
python3 -B polarization/replay_polarization.py --inventory
python3 -B polarization/test_evidence.py
```

For a fresh serial run with the [audited base](../directional/README.md#verification) and the 9,536 MiB guard, use

```sh
python3 -B polarization/replay_polarization.py
python3 -B polarization/replay_polarization.py --compare
```
