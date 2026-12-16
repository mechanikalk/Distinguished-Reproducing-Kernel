# Recovering the two adjoints from the compact zero entries

[Joint criterion](RowsEntry.lean#L28) · [Ordered products](RowsOperators.lean#L32) · [Field on the original axis](RowsInternal.lean#L27) · [Theorem inventory](rows-propositions.md)

Let \(K(x,y,z)\) mean that comparing \(x\) with \(y\) returns the label \(z\). Keep just the three marks \(e,f,o\) and the binary relation \(Q(x,y) \iff K(x,y,o)\). The main result is an exact test on this relation for the extra symmetry that links the two generators. The proof uses no list of possible geometric families.

## Which operator belongs to which side?

Use the recovered pairing \(h(x,y)=x_1 y_1^\dagger+x_2 y_2^\dagger\). On homogeneous representatives \((t,x)\), the hyperbolic boost and compact rotation generators are
\[
 B_v(t,x)=(h(x,v),tv), \qquad C_v(t,x)=(-h(x,v),tv).
\]
The adjoint of a generator depends on the form.

| Generator | Positive form \(t s^\dagger+h(x,y)\) | Indefinite form \(t s^\dagger-h(x,y)\) |
|---|---|---|
| Hyperbolic \(B_v\) | Self-adjoint | Skew-adjoint |
| Compact \(C_v\) | Skew-adjoint | Self-adjoint |

[The proof on the recovered scalar axis](RowsOperators.lean#L32) supplies all four identities. Each generator is skew-adjoint for the form its motion preserves. These identities describe the linear generators. They do not assert that a finite transformation has the same adjoint sign.

The table itself has another pair of operators. On its two marked coordinates they are the self-adjoint exchange \(H(a,b)=(b,a)\) and the skew-adjoint spatial turn \(A(a,b)=(-b,a)\). Both act on the same rows. To [recover them](RowsPole.lean#L50), test against corresponding points on the two axes.

* For \(H\), interchange the two lists of compact zeros.
* For \(A\), keep the second list from the exchange and use negative poles in the first. A [pole](RowsPole.lean#L29) is exactly a unit reading in the incidence construction below.

The [spatial turn](RowsTurnOperator.lean#L59) preserves both tables and signed area. Its square is negation. It takes the first mark off its ray, which rules out its being a scalar action.

## What distinguishes a scalar phase?

For each nonzero \(x\), set \(y=Ax\) and \(z=Hx\), allowing any representatives of those rows. [The two comparisons](RowsJoint.lean#L28) give
\[
  h(x,z)=0\ \land\ h(y,z)=0
  \quad\Longleftrightarrow\quad
  \operatorname{Area}(x,Ax)=0.
\]
The right side says \(Ax\) lies on the ray of \(x\). The left side tests the original row and its turn against **the same exchanged row**. The formal test [uses only the marks and compact zero entries](RowsJoint.lean#L43).

For a returning table, existence of one such live row is equivalent to `CentreRoots K`. This says every central involution has a central square root, with powers compared on rows. Another [equivalent test](RowsTurnSelection.lean#L70) uses a comparison-preserving transport \(T\). Its three images \(a=Te,\ b=Tf,\ t=Ta\) must satisfy \(\operatorname{Area}(a,b)=t\) and \(K(e,t,o)\). The [marked test](RowsTurnSelection.lean#L26) forces centrality and the square law without assuming either.

In the recovered scalar field the condition is \(i^2=-1,\ i^\dagger=-i\). The [ordered product theorem](RowsOperators.lean#L32) makes it equivalent to existence of one direction map \(d\) satisfying, for every \(v,w\),
\[
 C_{d(v)}B_w=B_vC_{d(w)},\qquad
 C_{d(v)}C_{d(w)}=-B_vB_w.
\]
Both identities apply to every input. Together they force \(d(v)=iv\) for every direction, give exact four-factor return in the original order, and give a common skew-adjoint \(J\) commuting with every boost, with \(J^2=-I\) and \(C_{d(v)}=JB_v\). The theorem quantifies over the directions. It does not require \(d\) to be linear in advance.

**Existence is a separate question.** [Two closed examples](RowsExamples.lean#L30) each have marked return, a unique radial fixed set, and a normalized field and pairing on their own axis. One has the central phase and the other does not. The [twisted example](FrameExamples.lean#L68) even has individual candidates at every live point and continuing history. This separates those simultaneous constraints from the extra joint test. It leaves open whether additional features of the intended datum imply that test. A skew square root alone does not establish completeness or selection of the full analytic complex pair.

## One incidence construction

[Intercept](RowsCut.lean#L22) asks for the radial height \(d\) above \(t\) such that the pairs \((x,y)\) and \(((t,d),(e,b))\) have the same incidence answers when their second points are scaled by every common radial probe. At \(b=o\) the convention is \(d=o\). In scalar notation this reads
\[
 I(x,y;t,b)=\bigl(h(x,y)-t\bigr)\operatorname{inv}_0(b^\dagger).
\]
The [division formula](RowsDivide.lean#L27) is proved from the incidence test. The test itself contains no scalar division. [Existence and uniqueness](RowsSolve.lean#L39) are proved for every request with radial \(t,b\), and the [second mark](RowsSolve.lean#L55) may be replaced by any other admissible one.

| Recovered value | Request |
|---|---|
| Pairing \(h(x,y)\) | \(I(x,y;o,e)\) |
| Adjoint \(a^\dagger\) | \(I(e,a;o,e)\) |
| Opposite \(-a\) | \(I(o,e;a,e)\) |
| Sum \(a+b\) | \(I(a,e;-b,e)\) |
| Difference \(a-b\) | \(I(a,e;b,e)\) |
| Product \(ab\) | \(I(a,b^\dagger;o,e)\) |
| Inverse \(a^{-1}\) for \(a\ne o\) | \(I(e,e;o,a^\dagger)\) |

[The two tables](RowsProgram.lean#L61) use the same construction repeatedly to read \((1+h)^3\) and \(\operatorname{inv}_0((1-h)^3)\), including the pole convention. The proof implements the existing cubic. It leaves the independent selection of the exponent open. The [coordinate comparison](RowsGraphTables.lean#L83) also preserves the domains, quadrance and spread in both signs.

[Row closure](RowsSpanGraph.lean#L49) uses no field. Given two rows and two radial coefficients, it supplies one row representing their linear combination against **all** probes. Each row has [unique coefficients](RowsSpanAxes.lean#L101) on the marked axes. Representatives of equal rows need not be identical points.

### Where functions enter

Lean can reason with the graph of a unique result in `Prop` without having a function returning that result in `Type`. No choice principle is used to cross that boundary here.

* [A callable intercept](RowsAssemble.lean#L28) on the original axis supplies all the operations. [The 16 field laws](RowsField.lean#L25) include nonzero inverse, the equality alternative in `Prop`, anisotropy and closure of sums of two norms. The zero inverse is fixed separately.
* [The field and Gram function](RowsInternal.lean#L27) are built on the subtype of radial points itself. The proof obtains the Hermitian identity from the native pairing and closure from the all-probe row theorem. It requires neither a field parameter nor a supplied Gram table.
* [The converse](RowsInternal.lean#L76) proves that a normalized presentation on this axis is equivalent to a callable intercept. [Explicit models](RowsModel.lean#L28) supply such a function. Constructing one for an arbitrary abstract returning relation remains open. The native joint criterion has no function premise.

## Exactly what has to return

[The marked return equivalence](RowsFold.lean#L37) starts with an arbitrary table. It isolates three simultaneous requirements.

1. The incidence geometry satisfies `Spine Q e f o`. Its ten fields require a unique origin \(o\), a live mark \(e\), the description of the first axis relative to \(f\), invariance of the radial pencil under a live change of base, reversal on that axis, an axis exchange, homogeneity, centering slides and the orbit of parallel scalings. These are genuine geometric requirements.
2. The reconstructed compact table preserves every comparison on each nonempty finite batch when the batch grows by a step, and supplies a comparison with a fresh output. This is `Release.Expands`. The table remains extensionally the same while the observed batch grows. [The equivalent agreement version](RowsFold.lean#L21) uses all labels. Even [one direction of contact preservation at the first mark](RowsRebuild.lean#L40) supplies the normalization of the incidence unit. This does not fix a physical length.
3. For each \(y=(b,1)\), **one** \(u\) must work for all \(x\) with \(Q(x,y)\), giving \(\operatorname{Area}(u,x)=1\). [The order matters](RowsOrder.lean#L46). Contacts at \((0,-1)\) and \((a,-1-ab^\dagger)\) force the first component of \(u\) to be \(-1\) and the second to satisfy \(u_2 a=a b^\dagger\) for every \(a\). Taking \(a=1\) forces commutation. [The reverse order](RowsOther.lean#L23) can already be realized without invoking commutativity.

[The original Start condition](RowsDuality.lean#L64) also has a binary formulation. It is equivalent to the spine, the marked identity \(Q(x,e)\iff\operatorname{Area}(f,x)=1\), and an area representative of every column. Under exact return the marked identity and the full column tests can instead be recovered as above. The spine and the restricted common-probe requirement still have to be justified from any weaker proposed datum.

[Rebuilding twice](RowsFold.lean#L61) preserves the table pointwise, its chart and its point logic. [The membership theorem](RowsEntry.lean#L48) records the original and both reconstructed returns on all three tables. It also proves that recording the phase on the second reconstruction is equivalent to the phase proposition itself. Membership consumes a proof and does not supply a missing one.

## Audit boundaries and files

The 37 new modules contain 126 theorems and five definitions. The three definitions on the native side are [Intercept](RowsCut.lean#L22), [AreaDual](RowsDuality.lean#L22) and [Rebuild](RowsRebuild.lean#L23). The two [coordinate relations](RowsGraphAxis.lean#L22) describe how an optional scalar presentation reads axis and plane points. None introduces an axiom.

* The [local inventory](rows-propositions.md) lists the 874 named theorems and 34 definitions across all 233 Lean files, with hypotheses and source links. The [type catalogue](rows-closure.json) indexes every declaration submitted to the replay, including upstream theorem statements. Each value contains the module, declaration kind and Lean type. The kernel generated 252 additional recursors.
* The [import check](rows-imports.json) counted 4,844 modules in the elaborator environment. No Mathlib module was loaded. The [combined replay](rows-audit.json) used a fresh kernel environment with zero imports and trust level zero. It checked 11,194 theorem proofs among 15,189 declarations and rejected a deliberately corrupted proof.
* The axis construction and the ordered product theorem each pass a dependency check excluding the two sample models, the model frame and the field-plane span lemma. The 92 new native proofs have a combined closure of 4,079 declarations using neither field-model namespace. The [joint test](RowsEntry.lean#L28) accounts for 3,329 of them.
* No replayed proof depends on an axiom, including `propext`, `Classical.choice` or `Quot.sound`. The [two membership checks](rows-replay.log) cover every replayed proof on the constructed table, on the countable complex model and universally under whole comparison. Lean's underlying type theory, computation and kernel remain the checking framework. The replay does not derive their soundness from the datum.

This folder is an independent copy. All 196 Lean sources inherited from the preceding checkpoint are byte-identical. The bundle requires the separate project's pinned predecessor modules and Lean 4.29.1. The replay reads the local sources directly without using cached local Lean objects. Run these commands from this directory.

```sh
python3 -B rows_imports.py
python3 -B run_rows.py --inventory
python3 -B run_rows.py --save
python3 -B rows_inventory.py
python3 -B rows_closure.py
```
