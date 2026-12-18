# Recovering the kernel action from contacts

The [five definitions](RHBareInput.lean) take a table $Q$ of contacts. No unit, frame, scalar type, cubic, table solution or observation predicate occurs in the definition of the resulting action

$$
C_Q=\text{ContactArea}(\text{ContactLevel}(Q)).
$$

The [formula theorem](RHBareFormula.lean#L56) has one hypothesis, the existing `Concise.ContactInput.datum Q`. It proves that every input has an answer, unique up to equality of whole rows, that every valid comparison agrees, and that the answer in recovered coordinates is

$$
\boxed{C_Q(x,y)p=(1+\langle x,y\rangle)^3 p.}
$$

The hypothesis supplies the geometry used to prove this statement. The separation between the five definitions and the hypothesis matters. The definitions can be evaluated as predicates on any relation. Their existence and uniqueness properties need proof.

## How to read the five definitions

A blank is a row with no contacts. Addition here is the existing `IntrinsicSum`. It ranges over total rules that treat blank rows as zeros and preserve agreement in each live direction. See the [directional tests](RHCalibrationAlgebra.lean#L24) and [proof of their relation to addition](RHCalibrationAlgebra.lean#L71). No scalar addition is supplied separately.

1. [ContactLevel](RHBareInput.lean#L22) uses $Q$ when some diagonal cell has a contact. Otherwise it uses the opposite of each column. Call the result $N$. The [diagonal distinction](RHBareLevel.lean#L23) is decidable on the given datum.
2. [ContactProduct](RHBareInput.lean#L29) reads the answer $z$ to $(x,y,p)$ one test $t$ at a time. The answer has contact with $t$ precisely when some [paired change](RHRepeatReading.lean#L15) has first component $H$ with $H(u,x)$ and $H(p,v)$, where $N(u,y)$ and $N(v,t)$. The [product theorem](RHBareProduct.lean#L55) identifies this with the action of $\langle x,y\rangle$ on $p$.
3. [ContactColumn](RHBareInput.lean#L35) adds the response of $(u,y)$ on $x$ to $u$, giving $b$. It then adds the response of $(x,y)$ on $b$ to $b$. The [column theorem](RHBareColumn.lean#L49) identifies the result as $T(u)=(1+\langle x,y\rangle)(u+\langle u,y\rangle x)$.
4. [ContactMinor](RHBareInput.lean#L41) compares the direct and crossed products on four points. In coordinates its action $M(u,v;k,l)$ multiplies a point by $\langle u,k\rangle\langle v,l\rangle-\langle u,l\rangle\langle v,k\rangle$. [Changing the two probes](RHBareProbes.lean#L31) contributes the same factor before and after the column operation.
5. [ContactArea](RHBareInput.lean#L47) accepts $z$ when one comparison whose initial minor has a witnessed contact satisfies
   $$
   M(u,v;k,l)z=M(Tu,Tv;k,l)p.
   $$
   The equality is expressed by a common output. [One such test forces the answer](RHBareBalance.lean#L43). The [converse covers every test](RHBareBalance.lean#L58), including repeated columns. The [universal version](RHBarePower.lean#L36) therefore needs no nonzero test.

The cube appears because the unscaled change contributes $1+\langle x,y\rangle$ to the area and each of the two columns carries a further factor of the same value. [The area calculation](RHChartArea.lean#L66) includes a zero final area. Cancellation uses only the initial comparison.

## Exact return and recovery

Let $A_Q$ consist of the cells of $C_Q$ whose result is independent of the input point. Recover $B_Q$ by replacing each column of $A_Q$ by its opposite, using the blank and addition of $A_Q$ itself. In formulas,

$$
\begin{aligned}
 A_Q(x,y)&\iff\forall p,q,z,\quad C_Q(x,y,p,z)\leftrightarrow C_Q(x,y,q,z),\\
 B_Q(x,y)&\iff\exists b,n,\quad \operatorname{Origin}_{A_Q}(b)
     \land y+_{A_Q} n=b\land A_Q(x,n).
\end{aligned}
$$

The [readings differ on the unit diagonal](RHBareRead.lean#L75). Return $B_Q$ if $Q$ has a diagonal contact, and $A_Q$ otherwise. Write this returned table as $T_Q$. [Exact return](RHBareFixed.lean#L30) means $Q\equiv T_Q$, with equality tested at every entry.

The [recovery theorem](RHBareRecovery.lean#L24) proves for **every** relation $R$ on the same points

$$
(R\equiv A_Q\ \lor\ R\equiv B_Q)
\iff
(C_R=C_Q\ \land\ R\equiv T_R).
$$

More precisely,

$$
\boxed{C_R=C_Q\quad\Longrightarrow\quad
(\operatorname{datum}(R)\iff R\equiv T_R).}
$$

The shared action is essential to the scope of this theorem. The rival supplies no unit, geometric hypotheses, input solution, or decision procedure. A [witnessed contact](RHBareFixed.lean#L23) decides which reading to use. The proof [recovers the frame](RHBareRecovery.lean#L55) from equality on this class of rivals.

### Scope of the reduction

The [earlier area operation](ACTION.md) asks for a recovered frame inside its definition. For that operation equality alone was sufficient to classify arbitrary inputs. The new contact operation agrees with it [on every input with a solution](RHBareTables.lean#L24). For an arbitrary rival the new proof uses exact return as well as equality of actions. It does not prove that every fixed relation has the formal geometry or that all point types are isomorphic.

The [comparison with the original tables](RHBareTables.lean#L37) comes after recovery. The partner reverses the opposed response where it is live, and returns the blank at a zero cell. Together they determine all admissible marked tables. The [record theorem](RHBareClosure.lean#L24) stores the formula, the recovery result, the table comparison and the record rule after proving them. The [closed example](RHBareClosure.lean#L67) has no free parameters.

## Verification

The [audit](audit/check_bare.py) checks the exact set of dependencies of the five definitions, the proposition inputs of every theorem and the absence of the earlier action package from the direct reconstruction. Theorems through `bare_recovery` use neither `rax_solution` nor `observe`, `ac_compact` or `ac_partner`. The proof uses recovered frames and arithmetic. The [inventory](verification/bare/inventory.tsv) and [replay totals](verification/bare/totals.json) separate the direct proof from comparison, recording and construction.

The 15 modules contain 39 theorems and five definitions. Empty-kernel replay checked 6,592 declarations and recorded 5,029 whole theorem statements, including the controls. Both deliberately corrupted proofs were rejected. The checked terms use no Lean axioms or Mathlib. This verifies the stated implications in Lean and the closed example.

Run the saved checks and then the single-worker replay from this folder.

```sh
python3 -B audit/check_bare.py --inventory
python3 -B audit/check_bare.py
```
