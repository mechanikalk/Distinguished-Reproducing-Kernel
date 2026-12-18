# One kernel action and two contact relations

Fix a relation $Q$ on a type $X$ satisfying the existing Lean proposition `Concise.ContactInput.datum Q`. Two results describe precisely what this selects.

* [The formula](RHActClosure.lean#L57) recovers one operation on points, independent of the name used for the unit. It determines every solution of the earlier two-table problem at every admissible unit.
* [The converse](RHActFiber.lean#L69) reconstructs two distinct contact relations from that operation alone. Among **all** binary relations on $X$, exactly these two have that operation. Both satisfy the formal datum.

Equality of relations here means pointwise equivalence on the same arguments. The point type stays fixed. No identification with an externally defined scalar field is used.

## Compute the action geometrically

For a cell $(x,y)$, take two columns $u,v$ whose alternating area $a$ is nonzero in a recovered frame. Apply the [backward chart map](RHChartArea.lean#L56) to both columns, and call their new area $b$. Define the response $C_Q(x,y)p=z$ by the balance

$$
\boxed{a z = b p.}
$$

Here $p$ and $z$ are points. [AreaResponse](RHActGeometry.lean#L24) binds the frame, columns and areas existentially. The frame condition `rw_marked` is explicit. The formal datum supplies such a frame. [One pair suffices](RHActBalance.lean#L42), and [every pair in every recovered frame](RHActSweep.lean#L24) gives the same balance. The output [exists and fills just one row class](RHActRecover.lean#L32), allowing for repeated names.

In the coordinates of any such presentation, write $r=\langle x,y\rangle$ and $d=1+r$. The chart map acts by

$$
u\longmapsto d\big(u+\langle u,y\rangle x\big).
$$

The [unscaled operation](RHChartArea.lean#L22) contributes one factor of $d$ to the area. Scaling the two columns contributes two more. Thus $b=d^3a$, and cancellation of the initial area gives the [same cubic at every cell](RHActClosure.lean#L42),

$$
\boxed{C_Q(x,y)p=(1+r)^3p.}
$$

The [earlier exponent test](RHChartWeight.lean#L81) also distinguishes three among the internal powers at the unit. The geometric definition contains no power, observation rule or kernel table. The proof comparing the definition with the existing solution uses the earlier reconstruction results.

## Recover the partner and the unit labels

Write $H_Q$ for the partner. If $c=(1+r)^3$ is nonzero, $H_Q(-x,y)p=z$ exactly when $cz=p$. When $c=0$, both $C_Q(x,y)$ and $H_Q(-x,y)$ return the blank row at every input. [Both cases occur](RHActTests.lean#L77). The zero case uses the existing total convention for the partner. There is no inverse of a zero operator.

The [complete criterion](RHActGeometry.lean#L40) says that $(i,U,V)$ is a solution exactly when

1. $H_Q(i,i)$ sends every point to the blank row.
2. $U(x,y)$ has precisely the outputs of $C_Q(x,y)i$.
3. $V(x,y)$ has precisely the outputs of $H_Q(x,y)i$.

The [opposite unit](RHActUnit.lean#L59) can give different labels. The [same symmetry](RHActUnit.lean#L42) moves between any two admissible units, and [transport of labels](RHActTransport.lean#L67) preserves the action at every point $p$. This is the sense in which the unit choice disappears. A unique named unit would contradict the opposite-unit example.

## Read both inputs from the one action

Use only the four-place response $C=C_Q$. [Recover the first relation](RHActDecode.lean#L23) by finding the cells whose result is independent of the input,

$$
A(x,y)\iff \forall p,q,z,\quad C(x,y,p,z)\leftrightarrow C(x,y,q,z).
$$

Use the blank and addition recovered **from $A$ itself** to [read the second relation](RHActDecode.lean#L57),

$$
B(x,y)\iff \exists o,n,\quad
   \operatorname{Origin}_A(o)\land x+_A n=o\land A(n,y).
$$

The [two relations differ](RHActFiber.lean#L43) on the unit diagonal. The original $Q$ agrees with one of them. For every $R$ on $X$,

$$
\boxed{C_R=C_Q\quad\Longleftrightarrow\quad R\equiv A\ \lor\ R\equiv B.}
$$

For the reverse reconstruction, a single answer copied from $C_Q$ into $C_R$ exhibits [a frame on $R$](RHActGeometry.lean#L32). The shared pattern of constant cells puts both solutions [on a common contact relation](RHActReturn.lean#L41). Unit independence then recovers the other relation. This [argument for a rival](RHActFiber.lean#L23) takes no proof of the datum on $R$. In the other direction, either presentation [preserves both actions in all four slots](RHActRecover.lean#L87).

## An independent way to compare candidates

For two proposed response graphs, require total answers in each cell, closure under equal output rows and preservation of directional agreement (5) for every live reference. [Two distinct input rows](RHActTwo.lean#L51) determine any such action once the answers there agree. The proof of this fact uses a recovered frame and no kernel solution.

Under the formal datum, [the full test](RHActSelection.lean#L86) is equivalent to equality with the selected pair. It checks these conditions and the existing `observe` predicate at two different admissible unit rows. That predicate includes cycle and inverse tests. The two unit rows are proved available. These checks classify proposed actions. They add no premises to `act_datum` or `act_closed`.

[One observation fails](RHActBlank.lean#L39) because a rule can repeat the unit answer at all inputs. [Fixing the blank](RHActTests.lean#L41) as well as checking one unit suffices.

## Scope and verification

The formal datum includes geometric conditions. [The normalized version](RHActClosure.lean#L24) lists the boxed point law and its remaining geometric hypotheses separately. [The four-coordinate example](RHCancelClosure.lean#L23) rules out recovery from that point law alone. The two-presentation result concerns one given response on one type. It leaves open a classification of all possible data across types.

[Recording](RHActClosure.lean#L79) follows the proofs of the formula and the converse. [The existence theorem](RHActClosure.lean#L95) constructs an instance with no free parameters. The universal result has the formal datum as its sole proposition input.

The 20 modules add 62 theorems and two definitions, `AreaResponse` and [CellAction](RHActCell.lean#L24). The [audit](audit/check_act.py) checks the actual proposition inputs and dependencies, including the absence of cubic and observation terms in `AreaResponse`. [The inventory](verification/act/inventory.tsv) lists every new declaration. [Replay](verification/act/totals.json) checked 7,115 declarations in an empty Lean kernel and recorded 5,470 whole theorem statements, including the controls. Both corrupted proofs were rejected. The audited proofs depend on no Lean axioms or Mathlib. This is a statement about the checked proof terms within Lean.

Run the saved check and then the serial, memory-guarded replay from this folder.

```sh
python3 -B audit/check_act.py --inventory
python3 -B audit/check_act.py
```
