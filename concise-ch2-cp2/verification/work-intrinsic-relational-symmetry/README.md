# From the comparison table to the two adjoint laws

[Direct criterion](RelationalCriterion.lean#L92) · [One application](RelationalOnce.lean#L106) · [Two applications](RelationalTwo.lean#L61) · [Operators](RelationalOperators.lean#L43) · [Closed witness](RelationalEntry.lean#L63) · [All statements](relational-inventory.md)

## Which side carries each operator?

The boost belongs to the hyperbolic construction and the compact generator to its compact dual. Their adjoint signs depend on which form measures both operators. For scalar codes in the returned coordinates write \(h(x,y)=x_1y_1^*+x_2y_2^*\). On homogeneous triples \((t,x)\) and \((s,y)\) write \(P=ts^*+h(x,y)\) and \(N=ts^*-h(x,y)\).

| Generator | Positive form \(P\) of CP² | Indefinite form \(N\) of CH² |
|---|---|---|
| Hyperbolic boost \(B_v(t,x)=(h(x,v),tv)\) | Self-adjoint | Skew-adjoint |
| Compact generator \(C_w(t,x)=(-h(x,w),tw)\) | Skew-adjoint | Self-adjoint |

Each generator is skew-adjoint for the form of its own geometry. Both squares are self-adjoint there. For \(w=iv\) the squares are opposite. The [operator theorem](RelationalOperators.lean#L43) exhibits a nonzero direction, rules out the wrong sign on each generator's own form in every nonzero direction and gives the product laws for all directions. Two opposite readings in the same table supply the phase \(i\) and its negative, where \(i^*=-i\) and \(i^2=-1\). Equality of codes is agreement of their readings.

## Which tests are still inputs?

Let \(K(x,y,z)\) mean that \(z\) is an answer at \((x,y)\). Use the carrier of names occurring in at least one of those three positions. Incidence \(Q=\mathrm{Links}(K)\) means that in at least one order the pair has an output with a constant row. Neither totality nor single-valuedness of the table is assumed.

[The equivalence](RelationalCriterion.lean#L102) says the earlier closure condition **cl_datum** holds on this carrier exactly when there are three marks \(e,f,o\) satisfying all of the following together.

1. **Direct return.** At every triple, \(K\) agrees with the readings computed by **JointRead**. The computation still uses the table to test paired motions, slides, the stopping scan and the comparison track.
2. **One missing answer.** \(K(e,e,e)\) is false. Under the other tests this is [equivalent](RelationalMotion.lean#L39) to the existence of a probe symmetry moving some point. One can then find an exchange preserving the actual answers label by label.
3. **Repeated motion.** On the [first pencil](RelationalRound.lean#L38), every radial point \(a\) other than \(o\) is reached by \(e\mapsto z\mapsto a\) using the same first leg of a paired change twice. For that midpoint every such change gives the same endpoint. The two legs preserve lines and all incidence probes in both orders.
4. **Neighborhood comparison.** For each neighbor of \(e\), choose two columns. Compare the neighbors and \(f\) against those columns. The [precise test](RelationalPatch.lean#L44) asks for reverse matches unique by incidence row among neighbors and compatible forward matches for each pair. The designated neighbor must have an image on the first axis. The probes themselves still range over the whole relation.

The last two tests use only \(Q\). On an arbitrary ambient type, [participation](RelationalCriterion.lean#L92) must also be checked. The restriction to participating names reevaluates the tests on the restricted table. No descent from an arbitrary larger type is asserted.

## What one more application gives

[One application](RelationalOnce.lean#L106) with the other three tests is equivalent to ordinary **WholeComparison** on a participating table. The first mark can be sent to each required radial target, with a unique name even among row copies of its image. This suffices for [commutativity of the recovered multiplication](RelationalOnce.lean#L65).

[Two applications](RelationalTwo.lean#L61) have three equivalent descriptions after the transverse representative has been recovered.

* The repeated motion test holds.
* Every scalar on the first pencil has a square root under the recovered product.
* At a distinct row with the same specified probes, a pair of reversed comparisons has incident outputs, **and** there is a response at every point. For each point \(x\), some positive even exponent \(2m\) is below an odd exponent \(2n+1\), and an admissible square value \(w\) gives \(d^{2n+1}w^{2m}=1\) for a diagonal answer \(d\) of \(x\).

The [weaker repetition test](RelationalTwo.lean#L46) needs only existence of two-step paths on live radial targets and probe matching in one order once single motion holds. Endpoint uniqueness and the stronger two-sided test follow. The response is the project's algebraic temperature relation. The proof supplies no dimensionful scale or cosmological evolution.

| Checked table | Single motion and other three tests | Incident reversal | Response | Repeated motion |
|---|---|---|---|---|
| [Real example](RelationalExamples.lean#L64) | Yes | Fails at every eligible pair | Exponents 3 and 2 work everywhere | Fails |
| [Second example](RelationalExamples.lean#L77) | Yes | Works at every eligible pair | Fails for every admissible exponent pair at the unit | Fails |
| [Constructed example](RelationalEntry.lean#L63) | Yes | Yes | Yes | Yes |

The real example additionally allows arbitrarily many finite strict extensions of each inhabited finite batch. The [singleton](RelationalExamples.lean#L35) passes direct return and both binary tests, but has the forbidden diagonal answer. These examples separate the conditions within the specified computation. They give no classification of all real or complex geometries.

## How the proof recovers the missing laws

1. [Direct reading](RelationalRead.lean#L64) supplies a first coordinate even for a name occurring only as an output. [The absent diagonal](RelationalCriterion.lean#L38) rules out an entirely silent relation and immediate termination. The scan therefore supplies a silent point, which the radial test identifies with \(o\).
2. [Parallel transport](RelationalRow.lean#L64) takes points with matching readings on both pencils into the same neighborhood of \(e\). A reverse match there determines their common row. Transporting back proves row agreement on all tests.
3. The [transverse contact](RelationalNearRaw.lean#L89), [vertical axis](RelationalNearView.lean#L85) and [whole-carrier motions](RelationalNearLift.lean#L90) follow. The proof [selects a partner](RelationalSelect.lean#L61) of the proposed transverse mark. It preserves the original first mark and origin.
4. [Substitution](RelationalSaturate.lean#L60) now follows even for output labels. Each direction of incidence transfer supplies the very hit needed for its local return proof. Thus the earlier saturated equation becomes a conclusion at the original marks. The full returned frame can use a different transverse mark.
5. [Recording](RelationalEntry.lean#L37) puts the input, recovery equivalence, exchange, reversal, fixed-state law and readback rule on this table at every finite depth. The inhabited fixed state for the specified update contains every point up to pointwise equivalence. This concerns states within a given table. Uniqueness of the entire table or the scalar field is open.

## Dependency and kernel audit

[Expanded input](relational-basis.md) · [Proof log](relational-replay.log) · [Signatures and dependencies](relational-audit.json) · [Combined input](relational-input.txt) · [Previous package](ObservedReturn.zip)

* The 27 main modules contain 104 theorem roots and 13 definitions. All 117 have empty declared axiom lists. The input itself unfolds to 46 project definitions, five structures with their constructors and 14 core declarations. The earlier rule used 54 project definitions and four structures. The counts measure dependencies. They do not count independent assumptions.
* The main graph uses no Mathlib or Drk imports, quotient primitives, opaque constants or declared axioms. The [37 exclusions](forbidden.txt), including the four-family search, are absent from its submitted dependencies. Some earlier project modules are available to the elaborator. Omitting the three model results leaves 4,689 declarations including 3,539 proofs independent of the field models.
* Lean 4.29.1 checked 14,767 submitted declarations and 253 generated recursors in an empty environment with no imports at trust level zero. It rejected a corrupted proof. Each of the three recording checks covered 10,901 theorem declarations, retaining their hypotheses.
* The closed witness constructs one solution in Lean. The recovery equivalences still require the stated conditions for an arbitrary table. Membership as proved here does not remove the premises of a proof or supply the kernel and its logical rules.

## Historical statements

[Name-by-name ledger](relational-history.json) · [Arithmetic repairs](arith/README.md) · [Logical reductions](logic/README.md)

**4,908 of 7,343 historical names** now have their original statements proved or retained without declared axioms. This includes conditional propositions and generated helpers. The remaining 2,435 comprise 2,271 names in the group with quotient dependencies in their original types, 162 proposition equalities and two search statements.

The arithmetic supplement recovers 63 original names. Of these, 58 are defining equations. The other five include the two cubic coefficient identities and nonvanishing of the projective number. All 113 shared Cauchy support obligations have proofs, including the rational field laws. These supporting results receive no separate credit in the ledger. The cubic identities verify the specified cubic. Deriving its degree uniquely from simultaneous constraints remains open.

The logic supplement reduces the 162 proposition equalities to 22 distinct requirements at the indicated universe instances. The nine remaining biconditionals together are equivalent to particular instances of dependent function extensionality and a propositional split of equality on arbitrary types. No additional historical names receive credit for these reductions.

Both supplements work with historical library definitions, including Mathlib. The arithmetic replay uses primitive quotients without quotient soundness. The supplements are separate from the main argument. They do not establish an intrinsic construction of the complete complex field, or selection of CH²/CP² among unrestricted geometries.

## Verification

The portable checker reconstructs the inputs, verifies the two supplements, checks the saved evidence and validates the file hashes. It uses Python's standard library.

```sh
python3 -B check_relational.py
```

Fresh replays require the compiled earlier modules and toolchain in the original verification workspace. The [runner](lean.sh) and [module paths](lean_path.txt) record the configuration. The archive includes the pinned earlier evidence and sources. It omits the installed toolchain and compiled workspace.

```sh
ulimit -s 65520
python3 -B replay_relational.py
python3 -B arith/replay_arith.py
python3 -B logic/replay_logic.py
```
