# What the comparison table can resolve

[Recovery](RangeReturn.lean#L54) starts with the existing [whole comparison condition](../work-native-total-comparison/NativeTotalCompare.lean#L46) on the ternary table \(K\). It derives a comparison of radii, the unit, how a step changes a bound, and a least nonempty fixed set under radial closure. [The constructed complex instance](RangeModel.lean#L27) proves existence and uniqueness for this last operation with no field parameter. The same instance has distinct nonempty fixed sets for the raw update.

## Five entries of the table

Write \(K(x,y)=z\) for the relation \(K(x,y,z)\) once return gives functionality, and \(D(x)=K(x,x)\). Define \(x\preceq_K y\) by asking for representatives \(u,v\) with

\[
  D(x)=D(u)=K(u,v),\qquad D(y)=D(v).
\]

[Precedes](RangeRows.lean#L26) uses just \(K\) and existential witnesses. It mentions no origin, scale, coordinates, arithmetic, order, field, dimension or temperature. Lean proves

\[
 x\preceq_K y\quad\Longleftrightarrow\quad D(x)\le D(y)
 \quad\Longleftrightarrow\quad \langle x,x\rangle\le\langle y,y\rangle.
\]

This is a preorder. Two different directions can have the same radius. No totality of the scalar order is needed.

* For the forward implication, [the projective spread calculation](RangeSpread.lean) gives \(\lvert K(u,v)\rvert^2=s(u,v)^3D(u)D(v)\), with \(s+q=1\) and both spread \(s\) and quadrance \(q\) nonnegative. Substitute the five readings and cancel the positive \(D(u)\). No choice of a cubic root or phase is needed.
* In the reverse direction, [the construction](RangeRows.lean) places a representative of the smaller squared radius on the first axis. A second coordinate realizes the difference of the two squared radii. The two representatives have the prescribed diagonals and exactly the required mixed entry.
* [The least points](RangeRead.lean#L104) are precisely the origins. Any least point compared with itself returns the same unit. This recovers an algebraic unit. It supplies no length in physical units.

For example, in a two-coordinate realization take \(u=(1,0)\) and \(v=(1,1)\). Then \(D(u)=K(u,v)=8\) and \(D(v)=27\), so \(u\preceq_K v\). Switching the representatives to a different direction with those diagonals leaves the test unchanged.

## Expansion and thermal readings

Let \(F(S)=S\cup\{K(x,y): x,y\in S\}\) be the existing [retained update](../work-intrinsic-contact-recovery/thermal/ReturnStages.lean#L21). Let \(B(m)=\{x:x\preceq_K m\}\). The [transport theorem](RangeCover.lean) is a statement about this update and the table alone, valid for **arbitrary** sets of points.

\[
x\prec_K D(x),\qquad
F(S)\subseteq B(D(m))\ \Longleftrightarrow\ S\subseteq B(m).
\]

If \(S\) attains a greatest radius at \(m\), the next greatest radius is attained at \(D(m)\). The proof includes all old points and every mixed comparison. It does not assume that a greatest radius exists.

The [earlier thermal calculation](../work-intrinsic-temperature-return/README.md) uses \(D(x)^i w(x)^j=1\) for represented positive rational temperatures \(T=j/(2i)\). At any common positive represented temperature the response order is exactly the [reverse of the five-entry order](RangeThermal.lean). At each \(T=1/(2i)\), \(i\ge1\), a weight exists at every point. [Inclusion of all tests at this single temperature](RangeUniform.lean#L26) recovers \(\preceq_K\) as well. In particular the order can be read entirely inside the strict branch at \(T=1/4\).

For a nonnegative scalar \(m\), let a point pass the closed test if some represented \(0<T\le1/2\) gives \(mw\ge1\). This compares its relative response against the recovered unit. [The closed test on all of \(S\)](RangeCover.lean#L89) is equivalent to \(F(S)\subseteq B(m)\). Thus the next state's range already describes the threshold test. No measurement floor is postulated.

| Which available labels can resolve the entire current state? | Lean result |
| --- | --- |
| A label from \(S\) | None, since its own diagonal strictly exceeds it. |
| A label from \(F(S)\) with the ceiling allowed | [Exactly](RangeNext.lean#L52) the diagonals of points attaining a greatest radius in \(S\). |
| A label from \(F(S)\) below the ceiling | [Exactly](RangeNext.lean#L77) the unit when \(S\) is nonempty and contains only origins. Even independent choices of strictly admissible temperatures cannot help otherwise. |
| A label from \(F(F(S))\) when \(S\) has a greatest radius at \(x\) | \(D(D(x))\) suffices at \(T=1/4\). The [least scalar](RangeQuarter.lean#L60) at \(T=1/(2i)\) is \(D(x)^i\). |

For a nontrivial state with an attained maximum, two steps are therefore necessary and sufficient to obtain an adequate **returned** label at some strict reading. Even when the state has no greatest point, each ball has its own greatest radius. They do not assert that the state physically uses a particular label, temperature or timetable.

## Which fixed point is unique?

There are two operations to distinguish. All equalities of sets below mean pointwise equivalence.

1. **The raw update \(F\).** [Two nonempty fixed sets](RangeFixed.lean#L36) are the whole carrier and the range of \(K\). Every output is on the scalar axis, so the second axis mark \(f\) is absent from the latter. Strict expansion of finite histories does not imply uniqueness of an infinite set of labels.
2. **The update followed by radial closure.** Write \(H(S)=\bigcup_{y\in S} B(y)\). [Fixed](RangeFixed.lean#L31) means \(S\ne\varnothing\) and \(S=H(F(S))\). This operation uses the five entries above to include every point below an available radius. It is an explicitly defined operation. The raw update does not require adjoining those points. [Hull tests](RangeGenerated.lean) show that \(S\) and \(H(S)\) have exactly the same upper bounds.

Starting from the origin, write \(S_n=F^n(S_0)\). Lean proves \(H(F(H(S_n)))=H(S_{n+1})\), with strict increase at every step. The union \(G=\bigcup_n H(S_n)\) is the [least nonempty fixed set](RangeGenerated.lean#L71) of the second operation. A point belongs to \(G\) exactly when a label at some raw stage resolves it at a strictly admissible temperature. This gives a concrete way to test how much of the full state the iteration reaches.

[Uniqueness](RangeUnique.lean#L39) for the second operation is equivalent to each of the following properties.

- \(G\) is the entire carrier.
- Every nonnegative scalar is bounded by some natural mark.
- Every nonempty [raw fixed set](RangeUniform.lean#L96) covers the whole carrier after taking \(H\).
- Every nonempty set closed under just the diagonal operation contains a single scale that resolves any specified finite batch at \(T=1/4\). This is [an equivalence](RangeUniform.lean#L76) without any radial-closure requirement on the set.

More generally, for any finite batch drawn from \(G\), [uniform](RangeUniform.lean#L55) produces a stage bound that works for every inhabited history carrying all its diagonal outputs forward. At every sufficiently late stage one actual label resolves the entire batch at \(T=1/4\). The witness can depend on the history and stage. The proof does not require choosing an infinite sequence of witnesses.

The bound on scalars is proved in the [countable complex tower](RangeModel.lean#L27) and in [its real base](RangeReal.lean#L51). Both have unique nonempty radially closed fixed states. The real base fails the phase matching test. These results do not select the complex phase, prove analytic completeness or supply a physical cycle. They also leave open whether the comparison condition alone forces the scalar bound on every carrier.

## Proofs and their labels

[The first extension](RangeBits.lean) consists exactly of the two bit labels. [Early](RangeReturn.lean#L27) records a true proposition with a label in that extension and the same label in every nonempty radial fixed set. Under whole comparison, `Early K P ↔ P`. This includes the proof of the recording rule itself. Recording a proposition still uses its proof. Assigning either bit to an arbitrary proposition requires a decision for that proposition.

The [declaration index](Declarations.md) includes 99 theorems and seven explicit definitions in 21 modules. The [full report](range-audit.json) also includes two compiler-generated match definitions, transitive dependencies, empty axiom lists and 37 excluded historical modules. The abstract derivation has 3,797 submitted dependencies including its roots. It is checked separately from the field examples. No Mathlib, Drk, energy ledger or historical four-family classification is used.

[Clean verification](verify.log) compared the proof archive and source audit byte for byte. The detached checker rechecked 5,293 declarations including 3,769 proofs with no imports, no axioms and kernel trust level zero. Each proof was checked under both membership rules on the constructed table, the countable complex table and universally under whole comparison. The negative control replaced the proof of `Range.recovery` in memory with `Prop` and required rejection of that declaration.

Run `python3 -B replay.py` here for standalone replay with the pinned Lean 4.29.1 compiler. Set `CONTACT_LEAN_ROOT` if the matching compiler has moved. Run `python3 -B check.py` to rebuild the extension and repeat both replay tests using the sibling predecessor builds. The kernel, Lean's type theory and the meanings chosen for the formal predicates remain part of the trust boundary.
