# Which adjoint belongs to which side?

There are two generators with a common spatial direction \(v\). For a homogeneous vector \((t,z)\), put
\[
  B_v(t,z)=(h(z,v),tv),\qquad C_v(t,z)=(-h(z,v),tv).
\]
Here \(h\) is linear in the first slot. \(B_v\) is the boost on the hyperbolic side and \(C_v\) is the compact generator. The adjoint depends on the form.

| Form used for the adjoint | \(B_v\), hyperbolic | \(C_v\), compact |
|---|---|---|
| \(H_+((t,z),(s,w))=t\bar s+h(z,w)\) | self-adjoint | skew-adjoint |
| \(H_-((t,z),(s,w))=t\bar s-h(z,w)\) | skew-adjoint | self-adjoint |

The [four identities](StreamPair.lean#L24) use the [generators recovered from the two forms](../work-intrinsic-product-cycle/CycleForms.lean#L44) in the off-diagonal block class. If each generator is tested in its own defining form, **both are skew-adjoint**. The self/skew distinction appears when the same form is used for both. The identities hold even over an involutive field with trivial involution. They alone cannot force a complex unit.

## Two transformations of a table

The new [paired direction theorem](StreamTransport.lean#L25) begins with arbitrary maps \(d,e\) on the plane. Require the mixed product identity
\[
 C_{d(v)} B_w=B_v C_{d(w)}
\]
in every direction, the same identity for \(e\), and \(K_+(d(v),e(w))=K_+(v,w)\) on the compact table. These simultaneous requirements are equivalent to
\[
 d(v)=av,\qquad e(v)=bv,\qquad a^\dagger=-a,\quad b^\dagger=-b,\quad ab=-1 .
\]
Thus \(ab^\dagger=1\). [Both tables are preserved](StreamPair.lean#L41) at every pair, including at the negative pole, and
\(C_{av}C_{bw}=-B_v B_w\).
The maps act on opposite slots. Identifying them is equivalent to \(a^2=-1\).

[Positive reproduction](../work-intrinsic-phase-growth/GrowthSelection.lean#L13) supplies such a pair inside the original field. For a sequence with the two maps approaching one another we also use [radial uniqueness](../work-intrinsic-comparison-range/RangeUnique.lean#L27). These are existing hypotheses of the field model. The new construction uses no classification of families, root oracle, analytic completion or choice of a limit.

### How the projections supply a common turn

Write \(D=K_+(v,v)_1\), \(q=1/D\). Positive reproduction gives a [skew scalar](BalanceSkew.lean#L23) \(k\) and a section \(v\) with \(kk^\dagger=D\). The lower and upper slopes \(L_n,U_n\) of the [dyadic projection columns](BalanceColumns.lean#L67) satisfy \(L_n U_n=q\). Consequently
\[
 A_n=kL_n,\qquad B_n=kU_n,\qquad A_nB_n=-1
\]
at **every** stage. [The two maps preserve all paired comparisons exactly](StreamTransport.lean#L62).

The only new definitions in the 22 stream modules are the following.

* [NearSq](StreamBase.lean#L21) means \(N(a-b)\preceq t\), where \(N(a)=aa^\dagger\) and \(a\preceq b\) means that \(b-a\) is a represented norm.
* [JointTail](StreamBase.lean#L25) means that for each nonzero represented tolerance \(t\), every sufficiently late term of either stream is within that squared tolerance of every sufficiently late term of the other. The indices vary independently. A stream joined to itself is Cauchy.
* [PlaneTail](StreamPlane.lean#L25) applies this test to both coordinates.

On the Cauchy streams this equality is symmetric and transitive, separates original constants, and respects addition, negation, conjugation and multiplication. Inverses work [under a uniform lower bound on squared norms](StreamInverse.lean#L48). No quotient type is used.

With radial uniqueness the two columns represent the same reading. Hence the square of that reading is \(-1\) and its norm is \(1\) by the exact paired identity. [One turn](StreamReturn.lean#L32) acts on all Cauchy plane inputs and squares to the half-turn. It preserves the compact cubic and the negative **denominator** in this equality. For original pairs with nonzero denominator it preserves the negative reciprocal as well. The mixed product identity already holds at every finite stage.

## What the temperature test detects

The project's [negative table](../work-intrinsic-phase-growth/GrowthSymmetry.lean#L18) uses a reciprocal with value zero at a zero denominator. For the first mark \(u=(1,0)\), consider the same left-hand map in both slots. Its denominator and returned label are
\[
 F_n=(1-A_n A_n^\dagger)^3,\qquad
 P_n=(\operatorname{chartInv}(F_n),0).
\]
The denominator tends to zero. At a late index, any **fixed** bound on the squared norm of the reciprocal [can hold only at an actual zero](StreamCap.lean#L24). Indeed, if \(F_n\ne0\), the product \(F_n\operatorname{chartInv}(F_n)=1\) contradicts the chosen bound as soon as \(N(F_n)\) is sufficiently small. In this case \(F_n=0\) is equivalent to \(A_n=B_n\).

[History.Visible](../work-intrinsic-retained-state/HistoryResolution.lean#L27) quantifies over the permitted temperature readings, including changes of temperature under the ceiling. For any fixed observation scale \(m\), [visibility of an axis value](StreamThermal.lean#L24) \((z,0)\) implies \(N(z)\preceq 1+N(m_1)\). Applying the bound gives the following [eventual equivalence](StreamThermal.lean#L62).
\[
 \operatorname{Visible}(m,P_n)\ \Longleftrightarrow\
 A_n=B_n\ \land\ \operatorname{Visible}(m,0).
\]
The cutoff index can depend on \(m\).

[The selection theorem](StreamSelection.lean#L47) works for arbitrary direction maps satisfying the two mixed product laws and the paired compact table. If the two readings at the mark join and **one fixed scale sees the same-slot negative diagonal arbitrarily late**, at one of those observed stages the maps agree everywhere and give an actual compatible operator on the original field. It preserves both tables and has the required signed products. The [converse existence statement](StreamSelection.lean#L76) uses constant maps from an exact solution. This characterizes the earlier marked exchange and rotation test. It does not prove that such a scale is available.

### Why the order of the quantifiers matters

In the [twisted model](StreamModels.lean#L41), reproduction, radial uniqueness, expansion and retained history all hold. The paired maps approach one common reading with square \(-1\). No scalar of the original field represents it. For the same-slot labels of this sequence the following two statements hold together.
\[
  \forall n\ \exists m\ \operatorname{Visible}(m,P_n),
  \qquad
  \forall m\ \exists r\ \forall n\ge r\ \neg\operatorname{Visible}(m,P_n).
\]
This rules out inferring a common persistent scale from the listed growth conditions. The bound on permitted temperatures is already included.

There is a second caution. The [ordered complex example](StreamModels.lean#L80) has an actual scalar \(a\) representing the limit and \(a^2=-1\). At \(a\), the diagonal returns the origin. With opposite slots \(A_n,B_n\) it also returns the origin at every stage. Along the same-slot approximants \(A_n,A_n\), however, the inverse labels are not even Cauchy. Thus requiring persistent visibility for **every** approach would exclude this successful model. The existence criterion above requires one suitable approach. The project uses the algebraic continuation of the chart at the mark, so this pole test does not assert that the mark is an interior point of the hyperbolic ball.

## What descends to the original scalars

For a single column, [agreement with an original constant](StreamSquare.lean#L43) is equivalent to that constant lying between the two slopes at every stage. The same existence test holds for [a skew scalar times the column](StreamUnit.lean#L51). A limit of represented norms which belongs to the original field is itself a represented norm. [The proof](StreamDescent.lean#L23) uses the identity \(2px=p^2+x^2-(p-x)^2\) at a single positive tolerance.

Under positive reproduction and radial uniqueness, [every lower column has an original scalar limit](StreamSigns.lean#L48) if and only if the following conditions hold together.

1. The involutive field is a [complexification over a fixed field](../work-intrinsic-phase-growth/GrowthCoordinates.lean#L21).
2. For every \(x=x^\dagger\), at least one of \(x,-x\) is a represented norm.

The second condition is equivalent, under radial uniqueness, to a [dichotomy for Cauchy readings](StreamDichotomy.lean#L52). At any positive tolerance a reading is eventually inside the tolerance of zero or its squared norm is eventually bounded below by some positive represented norm. This gives [cancellation](StreamCancel.lean#L71) in the constructive sense that \(fg=0\) and \(f\ne0\) imply \(g=0\).

The [Pythagorean complex model](StreamSplit.lean#L65) has a complex unit, positive reproduction and radial uniqueness, but the second condition fails. A fixed scalar \(p\) has \(p^2=q\) at the first mark. The lower stream \(L\) squares to \(q\) yet represents neither \(p\) nor \(-p\). Both \(L+p\) and \(L-p\) therefore represent nonzero readings, and their product represents zero. Treating all these readings as a field would erase an essential obstruction.

## Scope and verification

The general results use the project's [involutive field model](../work-field-witness/ClaudeField.lean#L10), with the indicated field laws, equality decision in Prop, anisotropy and closure of sums of two norms. The construction of the common turn uses positive compact reproduction and radial uniqueness. The thermal implication uses the specified sequence, product and table identities, agreement of the two readings at the mark, and the fixed-scale visibility test. The example theorems supply their own field instances. The [inventory](stream-propositions.md) lists all local statements with their actual hypotheses. Neither the primitive relational origin of every field law nor uniqueness of the full CH²/CP² geometry or of the complete scalar continuum is proved here.

The [replay](stream-replay.log) covers **507 named theorems** and 22 explicit definitions in 139 local Lean files. This adds 98 theorem statements and three definitions. The [machine report](stream-audit.json) records 10,803 checked proofs across 14,772 declarations in the transitive closure, including generated recursors. The kernel began with an empty environment, zero imported modules and trust level zero. The deliberately corrupted control was rejected. The proof closure has no axiom dependencies, quotient primitives or Mathlib dependencies.

The [runner](run_stream.py) separately traced 3,785 declarations for the common turn and 3,116 for thermal selection. It excludes the exact recovery and example results listed there. The earlier check on 59 native ray results also excludes both field-model namespaces. Two membership passes cover each checked proof on the constructed table, on the countable complex model and universally subject to the whole-comparison hypothesis. The [recording rule](../work-intrinsic-comparison-range/RangeReturn.lean#L40) consumes a proof and preserves its hypotheses. Recording a theorem cannot supply its premises or justify Lean's own checking rules.

The archive contains the local source files, source inventory, scripts, and verification outputs. Replay uses the independent checkout's pinned sibling modules and the Lean 4.29.1 toolchain. Run from this directory.

```sh
python3 -B run_stream.py --inventory
python3 -B run_stream.py --save
python3 -B stream_inventory.py
```
