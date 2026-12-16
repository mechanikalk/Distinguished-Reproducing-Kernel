# How transposition determines the adjoint

[paired_squares](TurnAdjoint.lean#L111) recovers both operator signs on the original carrier from the existing [script reproduction law](../work-intrinsic-reproduced-motion/RepeatLaw.lean#L53). It takes no operator, field, specified complex unit, square root, choice of samples, or list of candidate geometries as input.

## Reading an operator from the table

Write \(K(x,y,t)\) for a comparison with label \(t\). Write \(H\) for the recovered [coordinate exchange](../work-intrinsic-product-cycle/CycleReflection.lean), \(S_t\) for projective scaling by \(t\), and \(T_t=S_t H\). These are relations on the original points. The laws quantify over every representative. Ordinary return already gives [the self-adjoint, label-preserving exchange](../work-intrinsic-product-cycle/CycleReflection.lean#L100) with \(H^2=I\) on rows. The earlier [mixed product proof](../work-intrinsic-modulus/ModReturnPair.lean#L50) gives \(H T_i=T_i H=S_i\) under script reproduction.

1. **Adjoint.** Given ordinary return and \(K(x,y,t)\), [transpose_iff](TurnAdjoint.lean#L71) proves that \(K(y,x,v)\) holds exactly when both operators are total and \(\langle T_t a,c\rangle=\langle a,T_v c\rangle\) for all \(a,c\). Testing the unit suffices to read the adjoint scalar back. This works for every emitted label.
2. **Product.** [turn_mul](TurnAdjoint.lean#L86) gives \(T_u T_t=S_{tu}\) for every recovered product \(tu\). The statement holds in both directions as an equivalence of relations, including zero.
3. **Self-adjoint square roots.** For every diagonal \(K(x,x,d)\), the script law gives \(K(u,e,t)\) and \(K(e,u,t)\) with \(T_t^*=T_t\) and \(T_t^2=S_d\). A comparison \(K(t,t,s)\) and \(K(d,e,s)\) with the same output verifies the square. Such a root need not preserve all comparisons.
4. **Skew-adjoint motion.** In the same unit row and column there are \(K(z,e,i)\), \(K(e,z,j)\) and \(K(i,j,o)\) with \(i\ne j\). The labels satisfy \(i^*=j\), \(ij=e\), \(i+j=o\). The operator \(T_i\) is total, preserves every label, is skew-adjoint and squares to additive opposite. Its fourth power is equality of incidence rows. [column_operator](ScriptEntry.lean#L76) proves that the three-cell test for a given \(i\) is **equivalent** to totality, full table preservation and skew-adjointness, already under ordinary return.

The [homogeneous CH² and CP² calculation](../work-intrinsic-product-cycle/CycleForms.lean#L23) is related but has different types. With the positive reference form the hyperbolic generator is self-adjoint and the compact generator is skew-adjoint. The signs reverse for the signed form. Both signs also occur on the [real example](../work-intrinsic-modulus/ModCases.lean#L32). The additional constraint is a common scalar phase with the required product law. The relational result here does not identify every model with either analytic space.

## What remains in the hypotheses

The carrier is a Lean type, the comparison table is a ternary relation, and \(e,f,o\) are marks. Incidence is read from [Links](../work-native-internal-observation/NativeSightResponse.lean#L31). Scalar adjunction is a [grid and incidence condition](../work-native-polar-transport/NativePolarTransportBase.lean#L27). A [represented norm](../work-native-antipode/NativeAntipodeRepresent.lean#L27) is a product of a scalar with its adjoint.

| Input to the script law | Meaning |
| --- | --- |
| [Reports](../work-intrinsic-reproduced-motion/RepeatInput.lean#L49) | Every point can be transported to a reported representative. An already aligned point must be reported in place. |
| [LocalEdges](../work-intrinsic-edge-exchange/EdgeInput.lean#L54) | Each edge has a reflected edge satisfying both comparison tests at the marks. |
| [OrbitEquation](../work-native-orbit-return/NativeOrbitReturnBase.lean#L16) | The table agrees with the saturated joint reading at those marks. |
| Survival on [Shared](../work-intrinsic-common-motion/CommonInput.lean#L50) | At least one script exists on the comparisons retained under all script tests. |

An important restriction is already present in [Script](../work-intrinsic-driven-paths/PathPull.lean#L49). Its printed graph uses two incident labels related by [projective conjugation](../work-native-frame-recovery/NativeFrameCalculus.lean#L31). [Repeat.roots](../work-intrinsic-reproduced-motion/RepeatAction.lean#L94) uses this pair. A complex phase is therefore constrained at the script level, even though no complex number or operator is a parameter. Explaining the pair from a more primitive growth or invariance condition remains open.

The [ordinary return condition](../work-native-total-comparison/NativeTotalCompare.lean#L38) consists of [Trial](../work-native-total-comparison/NativeTotalBasis.lean#L43) and the orbit equation. Trial includes a constant row, an origin, an axis orbit, orientation and a stable exchange. The [earlier criterion](../work-intrinsic-reproduced-motion/RepeatLaw.lean#L57) derives ordinary return from the script law. The transpose, product and three-cell equivalences only need ordinary return. The existence of all the requested witnesses is proved here under the script law.

## What the reproduction condition contributes

Under ordinary return, [back_iff](ScriptBack.lean#L46) proves that the script law is equivalent to two simultaneous conditions.

* Every admissible script intersects at exactly one point.
* For each incident pair on the marked axis, a script reaches at least one endpoint.

[flag_iff and code_iff](ScriptCriterion.lean) express the same test on the plane of flags with a single generator. Rapid codes must have limits and addition, multiplication and conjugation must pass to those limits. Endpoint coverage remains part of the criterion. The proof does not infer that every point has a chosen sequence of approximations.

[script_roots](ScriptRoots.lean#L66) needs only the script law. It splits a scalar into two fixed components with norm \(r+s\) where \(r=a^2\), \(s=b^2\). [Ratio coverage](ScriptRatio.lean) finds a reached scalar \(z\) with \(rN(z)=s\), or the reverse order. [square_step](ScriptSquare.lean#L124) yields a fixed \(q\) with \(q^2=1+N(z)\). Thus \((a q)^2=r+s\) in the first case. This avoids division at zero. [Descent](ScriptDown.lean) returns the witness to the original points. The finite arithmetic and interval proofs in ScriptOrder, ScriptSpeed, ScriptDraw and ScriptSquare adapt the earlier native code and limit calculations to the weaker finite drawings.

[script_selection](ScriptEntry.lean#L23) keeps the original marks. Every orbit measurement recovers the same two opposite phases, arithmetic and the fixed square roots of the norms. [column_iff](ScriptColumn.lean#L36) characterizes these roots purely by existence of matching cells. For a functional table, [script_cells and fold_cells](ScriptEntry.lean#L41) derive symmetric return together with an asymmetric cell and record the conjunction in the solution.

## Fixed states and the remaining logical cost

[Range.Fixed](../work-intrinsic-comparison-range/RangeFixed.lean#L31) is a nonempty state fixed pointwise by the update followed by radial closure. The raw update has multiple fixed states. With ordinary return and reports, [fixed_dense](ScriptSearch.lean#L20) proves that for every such fixed state and every point, nonmembership is impossible. If membership is stable under double negation, this already gives the full carrier.

Under the script law, [unique_search](ScriptSearch.lean#L55) proves that uniqueness over **all** such radial states is equivalent to the limited principle of omniscience (LPO). For every binary sequence, either all entries are false or some entry is true. In this setting uniqueness is also equivalent to Markov's principle for binary search, since [the script law already implies weak LPO](../work-intrinsic-reproduced-motion/RepeatDecision.lean). The [finite-batch temperature bound](ScriptEntry.lean#L55) has the same cost. [search_iterate](ScriptSearch.lean#L72) records the equivalences at successive returns. Recording uniqueness itself still requires proof of the corresponding search statement.

The existence of a model satisfying the full script law has not been proved here. The existing countable complex example fails it. Ordinary symmetry preservation alone has not been shown to force the script conditions. The results do not establish absolute uniqueness of a universe, analytic completeness, or elimination of Lean's underlying type theory.

## Verification

The [statement index](Declarations.md) links each new proof. The [combined inventory](Propositions.md) distinguishes proofs checked in this replay from other project results. [Axioms.md](Axioms.md) identifies the older dependencies by namespace.

[ScriptReplay](ScriptReplay.lean) checks the new declarations and the preceding modulus package in an initially empty kernel at trust level zero. The source modules are elaborated with the installed compiler and previously compiled local dependencies. Replay submits the transitive declarations themselves, rejecting axioms, quotient primitives, unsafe or partial constants and the excluded family modules. A deliberately damaged proof must fail. The direct closures of `script_roots` and `paired_squares` also exclude both field-model namespaces.

The replay then constructs [verified bits](../work-native-intrinsic-bits/NativeIntrinsicBitsLogic.lean#L18) and [first-stage records](../work-intrinsic-comparison-range/RangeReturn.lean) for every checked proof, on the constructed table, on the countable complex model and under arbitrary whole comparison. These are records of the proved statements including all their hypotheses. Recording an implication does not supply its antecedent.

Run here with the same local dependencies and Lean 4.29.1. The source archive contains this extension, its audit and the predecessor reference.

```sh
python3 -B check.py --inventory-only
python3 -B inventory.py
python3 -B inventory.py transpose_iff
python3 -B inventory.py --axioms Concise.QuadranceSpread
python3 -B check.py
```

[The clean run](verify.log) checks 86 named theorems in 17 proof modules, with zero new mathematical definitions. The combined dependency closure contains 10,155 proofs and includes the entire previous modulus replay. The operator pair uses 4,826 declarations, including the 4,133 needed for root recovery. The project index and the kernel replay have different scopes. The former includes 2,718 earlier proofs with nonempty axiom lists, all outside this replay. The final command rebuilds the local proof modules in a temporary directory and compares the independent replay with the saved inventory.
