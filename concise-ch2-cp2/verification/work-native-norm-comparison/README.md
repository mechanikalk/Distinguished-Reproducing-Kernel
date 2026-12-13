# Recovering scalar arithmetic from compact measurements

The input is a full comparison table. The [return test](../work-native-total-comparison/NativeTotalCompare.lean#L38) checks the table against the relation reconstructed from its joint readings. From any successful return, [WholeComparison.ratios](NativeNormResults.lean#L36) gives the same arithmetic on either compact measurement graph. The [entry point](NativeNormBook.lean) attaches these results to every accepted depth of the separate Lean development.

## What the two readings give

Take the recovered origin \(o\). Write \(q\) for compact quadrance from \(o\) to a point \(x\), and \(t\) for the complementary two-point spread used in this project. They satisfy

\[
q+t=1,\qquad N(x)t=q,\qquad t\ne0.
\]

The first identity and representability of both readings hold [for every compact pair](NativeNormCompact.lean). The last two facts use the [origin calculation](../work-native-unit-projection/NativeUnitCompare.lean#L35). A point with \(q=t\) therefore has \(N(x)=1\). One can recognize the unit boundary without supplying the numeral \(1/2\).

In Lean a reading, an operation and its output are related by a proposition. The earlier [incidence drawings](../work-native-pencil-measure/NativePencilAxis.lean#L29) implement addition by shifts and multiplication by scaling. In particular, writing \(q/t\) means finding the unique \(n\) with \(nt=q\). An external division operation never enters this definition.

1. [DrawNorm](NativeNormDraw.lean#L15) takes all these ratios as \(x\) varies. Such a value is exactly a represented scalar norm \(zz^*\). The converse constructs a point with the required diagonal by perpendicular projection.
2. [DrawReal](NativeNormParts.lean#L15) takes all differences of two ratios. These are exactly the self-adjoint scalars. For the constructive direction, take consecutive \(u,v\) with \(u+v=x\) and \(v=u+1\). The [incidence proof](NativeNormDifference.lean) gives \(u^2+x=v^2\).
3. [RatioClosure](NativeNormClosed.lean#L37) proves that the resulting part contains zero, one and the marks. Addition, subtraction, multiplication and powers with marked exponents have unique outputs there. Each nonzero value has a unique two-sided reciprocal. Zero has none. A sum of two squares vanishes only when both inputs vanish. On the two bit values the derived conjunction and disjunction have the expected unique outputs.
4. Given a detected phase \(i\), [the coordinate theorem](NativeNormParts.lean) identifies each scalar with a unique pair \(a,b\) of fixed scalars and builds a unique scalar from every such pair. The two ratio differences agree with the independent [triangle reading](../work-native-triangle-coordinates/NativeTriangleDecode.lean#L69). [Both directions of the composition laws](NativeNormCompose.lean#L49) hold on the same graph

\[
(a,b)+(r,s)=(a+r,b+s),\qquad (a,b)(r,s)=(ar-bs,as+br).
\]

One source of emitted observations suffices to obtain exactly two opposite phases. Both support these laws. The [agreement theorem](NativeNormResults.lean) shows that switching between the quadrance and spread graphs preserves the norm image, the fixed part, the order and all coordinate pairs at a given phase.

## What is assumed

The [joint geometric tests](../work-native-intrinsic-tests/NativeIntrinsicTestPair.lean#L28) combine the [plane conditions](../work-native-intrinsic-tests/NativeIntrinsicTestPlane.lean#L31) with a dilation test. A successful return supplies these tests for the extracted incidence. A proof starting at a measurement graph uses the tests and the fact that the graph is one of the two compact measurements. The proof introduces no reading, arithmetic operation, scalar order or scalar field as an additional axiom. The ratio construction uses arithmetic graphs already derived in this project. This establishes agreement and closure within that geometry.

| Result | Geometric input beyond the joint tests |
| --- | --- |
| Ratios, fixed scalars and closure | Either compact measurement graph |
| Unique component formulas | A phase on that graph. One source yields the pair of phases |
| Finite precision comparisons | A representative of the reflected coordinates and coverage of polar contacts |
| Equality and unit contact by exclusion | Separation, obtained from uniqueness of intersection at one source |
| Reading the indexed result on the original incidence | An accepted key at the given depth and the direction sweep |

## Comparison and the remaining logical step

Write \(a\preceq b\) if \(a+n=b\) for a represented norm \(n\). Strict order also requires distinct endpoints. [Coverage](../work-native-projective-basis/NativeBasisCriteria.lean#L26) yields a visit to at least one member of a contacting pair. The proof must work whichever member is visited.

* [The trace identity](NativeNormGap.lean) for a self-adjoint \(k=s+d\) gives \(k(s+s^*)+N(d)=N(k)+N(s)\). On a finite Gaussian sample the trace \(s+s^*\) is a signed ratio. When the sample dominates its error, this gives the sign of \(k\). [The reciprocal calculation](NativeNormVisit.lean) handles a visit to the negative reciprocal of a bounded gap.
* [Scale comparison](NativeNormGlobal.lean) uses the inverse relation between the norms of contacting points. For a positive ratio \(r\), every represented norm \(n\) satisfies \(n\preceq8r\) or \(r\preceq n\).
* [Locatedness](NativeNormLocate.lean) sharpens this result. For every positive ratio \(a\) and positive ratio increment \(d\), it gives \(a\prec n\) or \(n\prec a+d\). The alternatives overlap. Applied to compact readings this works at any positive ratio resolution. For readings from the origin, [a witnessed separation](NativeNormRegion.lean) gives an interior or exterior witness. Two signed ratio readings admit an exact region choice as well.
* [Tightness](NativeNormResults.lean#L91) proves \(x=y\) exactly when neither strict comparison holds for self-adjoint inputs. Unit contact holds exactly when neither strict region holds. The proof uses uniqueness at a single source to exclude nonzero offsets smaller than every resolution. [The realization theorem](NativeNormRecover.lean#L53) avoids the global filling hypothesis. The older indexed path through total support still includes it.

The general statement is \(\forall x\,y,\ \neg\neg(x\preceq y\lor y\preceq x)\) on the fixed scalars. Extracting one direction uniformly remains open. So does proving exhaustive region choice for arbitrary points. The [membership equivalence](NativeNormBook.lean#L38) preserves the accepted values of the earlier solution. It does not discharge the geometric return tests or show that invariance alone selects the complete complex compact dual.

## Evidence

The [statement inventory](theorems.json) covers 83 named proofs in 24 modules. All 111 [owned declarations](core-owners.json) have empty axiom lists. No Mathlib or Drk module occurs in the audited imports. The [dependency checks](boundary.json) isolate six table definitions, 78 proofs free of Nat, and the five indexed membership proofs. Of the 78, 60 avoid the listed coverage and separation conditions and 19 also avoid Bool, Int and List. The six table definitions use Bool for the metric sign.

The [kernel replays](kernel-replay.json) start with zero declarations, zero imports and trust level zero. They submit 87 declarations for the six definitions, 5,188 for the geometric proofs, and 10,590 for all public proofs. The kernel additionally generates 11, 92 and 230 recursors respectively. This checks the Lean terms with no axiom declarations or quotient primitives in those dependency closures. The checking logic and the hypotheses in the statements remain explicit. See the [scope and open problems](foundation-progress.json).

With the predecessor checkpoints available, run the following in this directory.

~~~sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
~~~
