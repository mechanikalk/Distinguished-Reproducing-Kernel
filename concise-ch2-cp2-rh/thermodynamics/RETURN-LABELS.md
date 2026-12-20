# Can returned labels replace the blank-row requirement?

Yes. Two labels that [agree in one direction and differ elsewhere](#one-local-agreement-and-one-difference) suffice when returns use common labels. The following equivalent presentations in terms of $Q$ recover the blank before constructing either kernel. In each case the second local return equality in [the locked datum](../polarization/RHPolarSelection.lean#L46) stays exactly as it is. Its option to use an empty auxiliary table $T$ is distinct from requiring a point with a blank row in $Q$.

Call a point *common* when it belongs to [every direction](../Directions.lean#L11). Write $C(b)$ for $\forall i,\ b\in A_i$. Write $\sim$ between ordered pairs for the original [simultaneous projection link](../profiles/RHViews.lean#L21). These abbreviations depend only on $Q$.

## One local agreement and one difference

The shortest version uses just one positive entry outside a direction. Let the intermediate label in a return vary over points common to all directions. Keep the second local return equation unchanged. Then use
$$
\begin{gathered}
\exists i,p,t,\quad Q(p,t)\ \land\ t\notin A_i,\\
Q(k,r)\quad\Longleftrightarrow\quad
\exists b,d,z,\quad C(b)\land(x,k)\sim(d,b)\sim(x,z)\land Q(r,z)
\qquad\text{for all }x,k,r.
\end{gathered}
$$

[The first line](ThermalLocalSplit.lean#L42) supplies a positive entry and an actual direction that excludes its test. This is a statement entirely in the language of (4). The equivalent [two-label version](ThermalLocalSplit.lean#L26) uses (5) as well. Replace the first line with
$$
\exists i,p,y,t,\quad p\equiv_i y\ \land\ Q(p,t)\ \land\ \neg Q(y,t).
$$
Two rows look the same in one direction. One test distinguishes them. Neither label has to be chosen as the intermediate point of a return.

**How the blank follows.** A test that separates locally agreeing rows lies outside their direction. The [argument with a varying label](#let-the-label-vary-on-each-return) then shows that every common label is blank. Returning the positive entry supplies such a label. This proves a whole row vanishes, even though the two-label observation specifies only one failed reading.

**How the original input supplies the observation.** Return a positive entry through a blank. The first link changes a reading from yes to no. [The link itself supplies a direction](ThermalLocalSplit.lean#L13) in which a row with a positive entry is silent. That row and the blank agree throughout this direction and differ at the positive test. The direction and test can differ from those used to start the proof.

To see the constructive step, let $P$ mean that such a silent row with a positive entry exists in some direction $A_e$ with $Q(e,e)$. Track the assertion $Q(j,t)\lor P$ on the second slot $j$ of the link. Each generating projection supplies a witness for $P$, so the assertion is invariant. At the start the reading holds. At the end the reading fails, leaving a witness for $P$. This proves existence directly, without converting a negated universal into a witness.

The [three-row test](test_thermal.py#L1628) illustrates why the return matters. Take rows with positive tests $\{0,1\},\{0\},\{2\}$ respectively. The first two rows agree on $A_0=\{0,2\}$ and differ at $1$. Label $2$ belongs to every direction but its row is live. No positive row is silent on a direction with a positive diagonal, so links can only fix their inputs. The affirmative reading at $(0,1)$ cannot return through the common label. Here $0,1,2$ are just names.

The proof in each direction precedes selection. In particular the numerical labels returned by the constructed tables play no part in the input.

## One test and two distinguishable labels

Use the same label $b$ on every return. Require one test $t$ that distinguishes $p$ from $b$ and the following return equality for all $x,k,r$.

$$
\begin{gathered}
Q(p,t),\qquad \neg Q(b,t),\qquad C(b),\\
Q(k,r)\quad\Longleftrightarrow\quad
\exists d,z,\quad (x,k)\sim(d,b)\sim(x,z)\ \land\ Q(r,z).
\end{gathered}
$$

Only **one** negative entry is specified. [The equivalence](ThermalSharedEntry.lean#L52) quantifies $p,b,t$ existentially. There is no numerical label in this statement.

Here is why every entry in the row of $b$ must vanish.

1. [Symmetry](ThermalSharedLabel.lean#L30) follows by composing the return links. Also, a [test in every direction](ThermalSharedLabel.lean#L40) has the same reading on the second slots of any linked pairs. Every projection preserves that test.
2. Suppose $Q(b,y)$. By symmetry $Q(y,b)$. Returning this entry links a second slot $y$ to $b$. The common test $b$ therefore gives $Q(b,b)$.
3. Returning $Q(p,t)$ now gives $Q(p,b)$. The rows of $p$ and $b$ share the test $b$. Since $b\in A_p$, equation (4) forces those rows to agree. That contradicts the split at $t$.

This [derivation of the blank](ThermalSharedLabel.lean#L59) uses neither the local reading equation nor an arithmetic operation. In the other direction the original return law [allows one fixed name](ThermalSharedEntry.lean#L37) for the blank throughout. The name need only be unique up to row agreement.

## Let the label vary on each return

An alternative avoids naming a common label in advance. Take a positive entry whose test does not belong to all directions. Require the following equality for all $x,k,r$.

$$
\begin{gathered}
\exists p,t,\quad Q(p,t)\land\neg C(t),\\
Q(k,r)\quad\Longleftrightarrow\quad
\exists b,d,z,\quad C(b)\land(x,k)\sim(d,b)\sim(x,z)\land Q(r,z).
\end{gathered}
$$

Here $\neg C(t)$ is the negation of a universal statement. It does not ask for a procedure to find a direction excluding $t$.

[Fixing the first slot](ThermalDirectionReturn.lean#L28) in a link forces the second rows to agree. It follows that any contact of a common point is common. Suppose a common $a$ has contact with $y$. Return the distinguished entry $Q(p,t)$ using $x=a$. In the first link $(a,p)\sim(d,b)$ the common test $y$ forces $Q(d,y)$. The rows of $a$ and $d$ therefore agree. The rows of $p$ and $b$ must differ, since otherwise $b$ would touch $t$ and make $t$ common. This distinction allows [renaming the first slot](../overlap/RHProjectionDifference.lean#L22) to $d$ while retaining the second slot $p$. Cancellation then forces $p$ and $b$ to agree, a contradiction.

Thus [every common point is blank](ThermalDirectionReturn.lean#L51). Conversely every blank belongs to every direction. [Both implications](ThermalDirectionReturn.lean#L69) precede selection. [The alternative selection theorem](ThermalDirectionSelect.lean#L26) takes this version of the input all the way to the unique tables at every admissible unit.

**The distinction matters.** If the positive test may itself be common, the full relation on any inhabited carrier [passes the two return equations](ThermalDirectionBoundary.lean#L25) in this version. Every point belongs to every direction and no row is blank. This example applies to the modified first equation. It fails the original one.

## When a projection changes a row

There is a formulation that does not pick out a test or a label in advance. Keep one positive entry and the second return unchanged. In the first return, use a common label $b$ that may depend on the entry, as above. Require only that the projection links do not all preserve the second row.

$$
\begin{gathered}
\exists p,t,\quad Q(p,t),\\
Q(k,r)\quad\Longleftrightarrow\quad
\exists b,d,z,\quad C(b)\land (x,k)\sim(d,b)\sim(x,z)\land Q(r,z),\\
\neg\Big(\forall x,k,d,b,\quad (x,k)\sim(d,b)\ \Longrightarrow\ k\equiv b\Big).
\end{gathered}
$$

The middle line holds for all $x,k,r$. Here $k\equiv b$ means that the **whole rows** agree at every test. Changing the name of a row does not count as changing a row.

[Why this recovers the blank](ThermalMovingLabel.lean#L17) can be seen directly from the definition of a [projection link](../profiles/RHViews.lean#L21). Suppose a common label has a positive reading. Every generating projection would require a row $f$ with $Q(f,i)$ that is silent on some direction $A_e$. Then $i$ cannot be common. The preceding argument using this very entry makes every common label blank, a contradiction. So no generating projection is possible. Every reading of the second row is then invariant along every link. This contradicts the last line.

In the reverse direction, return any positive entry using the original first equality. Its first link carries the positive reading to a blank and therefore changes the second row. Thus [the two inputs are equivalent](ThermalMovingLabel.lean#L28) before using the second return or constructing the kernels.

One can even combine the first and last lines into [a single observable change](ThermalMovingLabel.lean#L48).
$$
\exists x,k,d,b,t,\quad (x,k)\sim(d,b)\ \land\ Q(k,t)\ \land\ \neg Q(b,t).
$$
The proof obtains this witness by returning the positive entry once the blank has been recovered. It never extracts an arbitrary witness from the negation of a universal statement. The full relation fails this test because all its rows agree.

## What the selected labels say

The [readback theorem](ThermalLabelReadback.lean#L47) identifies the common points and recovers contact from an actual output $l$.

$$
L(e,e,b)\ \Longleftrightarrow\ C(b),\qquad
L(x,y,l)\ \Longrightarrow\ (Q(x,y)\ \Longleftrightarrow\ L(e,e,l)).
$$

In ordinary scalar coordinates the [contact labels](ThermalLabelCycle.lean#L27) at the unit diagonal are $(8,0)$. The nearest contact of the second retained peak supplies $t=1/8$. It accepts $8$ and rejects $0$. This realizes the [shared-label formulation](#one-test-and-two-distinguishable-labels) with the outputs of a single cell. The point $1/8$ also witnesses the noncommon test in the [varying-label formulation](#let-the-label-vary-on-each-return). All three labels are obtained after selection.

For a general cell with pairing $z$, feed the two outputs $k,l$ back into the tables. The [next partner reading is blank](ThermalFeedbackSkew.lean#L24) exactly when $z+z^*=0$. [Cancellation](ThermalFeedbackInverse.lean#L46) uses the two shifted squared magnitudes. It does not choose a cube root. For the [exceptional pair](../joint-reflection/EXCEPTION.md) the two pairings are opposites with product three. In ordinary complex coordinates they are $z=\pm i\sqrt{3}$. Both produce the same two outputs $(-8,-1/8)$. On feeding these back, the $0$ in $(8,0)$ represents a blank row. The sequence is

$$
(-8,-1/8)\longmapsto (8,0)\longmapsto(1,1)\longmapsto (8,0).
$$

## What the cycle forgets

For every positive retained stage let $x$ be its peak and $z$ its nearest contact. Let $y,v$ be the corresponding points at any positive continuation. Both pairs return the same labels $(8,0)$. [Cross the inputs](ThermalFeedbackStages.lean#L37) and the blank readings separate the stages.

| Partner input | Earlier contact $z$ | Later contact $v$ |
| --- | --- | --- |
| Earlier peak $x$ | Blank | Nonblank |
| Later peak $y$ | Nonblank | Blank |

In fact the test at $z$ [identifies the row of $x$](ThermalFeedbackStages.lean#L24) among all points ever reached. For example the first two peaks are $1,8$ and the two contacts are $1,1/8$. The crossed pairings are $1/8$ and $8$, both different from one.

The fitted contact ratio decreases and the two measured entropy intervals are strictly separated even though the matched reports repeat exactly. Iterating one pair of labels has a period of two here. Retaining all the earlier rows makes those stages distinguishable. [Taking all paired outputs](FINITE-RETURNS.md) gives a stronger distinction. A collection returning in finitely many evaluations must be fixed after one. No physical rule requiring a reset follows from the alternating pair.

[Comparing the collections](ORDER-FROM-CONTACT.md) recovers their order. The unit diagonal tests a returned label for a tie. Testing all retained rows against the other nearest contact distinguishes the two possible orders.

The [main theorem](ThermalFeedbackReturn.lean#L27) starts at the original locked input. The [closed example](ThermalFeedbackModel.lean#L24) realizes the split, cycle, crossed observations and separated intervals on one solution.
