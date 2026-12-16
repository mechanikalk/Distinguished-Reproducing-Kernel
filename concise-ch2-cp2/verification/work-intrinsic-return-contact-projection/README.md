# Which conclusions come from the datum?

[Input](ReturnContactDatum.lean#L38) · [Scalar laws](scalars/ContactArithmetic.lean#L67) · [Recovery](ReturnContactTower.lean#L39) · [Solution and membership](ReturnContactClosure.lean#L38) · [Proof dependencies](projection-scopes.md) · [Local signatures](projection-inventory.md) · [Historical audit](historical-statements.md)

**The abstract recovery has one mathematical premise, `cpx_datum Q`.** Here `Q : X → X → Prop` is a binary incidence relation on an arbitrary type. The [input equivalence](ReturnContactDatum.lean#L45) preserves that same relation, and the [marked equivalence](ReturnContactBase.lean#L74) preserves the reference, origin candidate and displacement. This is a separate successor to the recurring-reading development. It admits exactly the same relations.

The [existence theorem](ReturnContactClosure.lean#L82) has no mathematical hypotheses. It builds on a specific field construction in the predecessor proofs. The abstract recovery excludes this construction from its proof dependencies. These are different claims. Existence gives a witness, while recovery works for every relation satisfying the formal conditions.

## What must be supplied

The [base](ReturnContactBase.lean#L38) and [last two tests](ReturnContactDatum.lean#L38) describe simultaneous conditions on one table. The marks and motions are existentially quantified. A contact of a point is a positive entry in its row. A radial probe of a point is that point itself or a point with no common contact with it. Two rows have the same reading along a direction when they agree on all its radial probes.

| Required by the formal input | What this restricts |
|---|---|
| Symmetry and displacement | Incidence is symmetric. A total, onto displacement takes the candidate origin to the reference. It preserves and reflects agreement on every occupied direction. At each step the old label meets the reference or its successor meets a radial probe of the reference. |
| Transverse direction | Some mark is silent on the reference direction and has a [forward turn](ReturnPositiveLabDatum.lean#L61) to the reference. A second action returns this mark. The composite is a line motion. |
| Radial targets | Apart from the origin candidate, each radial target passes the [positive preservation and overlap test](ReturnPositiveLabDatum.lean#L37). Its pair of line motions preserves positive entries. Any label retaining the reference's positive readings after two column steps must be that target. |
| Contacts of the reference | For each transverse reading on those contacts, one turn must take the entire set with that reading into the reference direction. We allow several labels for a row. |
| Stationary points | For each fixed point of the displacement, some reading absent at that point recurs somewhere after two steps. |
| Cyclic products | Choose one distinguishing pair of motions. For every paired motion, the two specified orders starting at the reference must end at labels with a common positive reading. |

These conditions still require justification if the intended primitive principle is simply preservation of old relationships together with production of new ones. The test on stationary points does not itself assert unbounded growth. The recovery gives growing histories for a normalized motion. No temperature-driven cosmological evolution or absolute physical length follows from that statement.

## What the proofs remove

* [Reflection](ReturnPositiveLabInverse.lean#L111) follows from positive preservation for the paired motions under the reach and direction hypotheses. The [turn proof](ReturnPositiveLabDatum.lean#L93) recovers full incidence bridges. The marked return and the conditions on directions remain.
* [One common turn](ReturnProjectedTurn.lean#L38) implies that two contacts with the same transverse reading agree on the entire table. Pulling two jointly silent rows back through the displacement brings them both into that contact set. This [identifies their rows](ReturnContactQuiet.lean#L37). The [omission argument](ReturnContactOmission.lean#L36) and [stationary case](ReturnContactStill.lean#L69) then force the origin to be empty. Hence [global visibility](ReturnContactVisible.lean#L57) follows. Replacing individual turns by a common turn is a substantive local condition.
* [The 12-label example](obstruction/ThirdLabCounter.lean#L127) satisfies every other condition of the [previous input](prior/reading-input.txt#L13236) and fails global visibility for every choice of the two directions. Its displacement recovers a lost entry after two steps at each label. The example cycles and has no ever-growing history of fresh labels. It does not decide the stronger requirement of continual expansion.

## Where arithmetic enters

[Before testing cyclic products](scalars/ContactArithmetic.lean#L38), the base with the stationary-point rule yields a separated chart, the axis and ring laws, a square root for every scalar, unique two-sided inverses away from zero, and the nonvanishing of a sum of norm values when the first is nonzero. There is a root of minus one differing from its adjoint. [A distinguishing motion](ReturnContactCycle.lean#L46) is therefore already available.

Fix any distinguishing pair `P,J`. For each paired action `A,B`, let `T` run `B` backwards and then apply `P`. Starting at the reference, compare `T` followed by `A` with `A` followed by `T`. [One common positive contact](ReturnContactCycle.lean#L58) suffices to identify the endpoint rows. The same fixed pair is used throughout. The [equivalence](ReturnContactCycle.lean#L82) justifies this replacement for every eligible pair.

In a separated chart the [scalar test](ReturnPhaseLabCycle.lean#L38) with one nonreal phase \(i\) reads

\[
x(i x^*)=(i x^*)x.
\]

Testing also at \(1+x\) proves that \(i\) commutes with every scalar. Cancelling \(i\) yields \(xx^*=x^*x\). The existing norm and commutation results then give full scalar commutativity. The [scalar corollary](scalars/ContactArithmetic.lean#L67) gives commutativity and a skew phase on the chart. Whether the base already forces the cyclic test is open.

## What returns and what remains open

The [fixed-reference equation](ReturnContactDatum.lean#L58) identifies the two cubic tables pointwise at an eligible mark. The [full recovery theorem](ReturnContactTower.lean#L39) produces both from the same incidence, with the same quadrance and spread, addition, subtraction, multiplication, exponentiation, inversion, conjunction, disjunction and point logic, a unique uniform unit on the chart, a skew phase and a formal response at 3/2. Each face satisfies the new input again. The two faces use the same response family. Existence and this conditional identification leave uniqueness of the underlying analytic CH²/CP² geometry open. The earlier [completion obstruction](prior/reading-input.txt#L13566) and [two examples disagreeing at twice the unit](prior/reading-input.txt#L13574) still apply by the input equivalence.

[Recording a proposition](ReturnContactClosure.lean#L72) at any two finite depths on all solution pairs is equivalent to proving it under the datum. Recording it on some pair is equivalent to the datum together with that proposition. The original hypotheses stay in place. Lean's logic and type formation rules remain the framework of every proof.

## Verification

The input uses 16 project definitions and one project structure, `Parallel`. The previous input used 15 definitions and two structures. The new statement changes the mathematical tests without reducing the total number of named ingredients. The [31 declarations used to state it](projection-scopes.md#what-enters-the-datum) include the logical primitives and constructors. No theorem or field model is among them.

| Checked scope | Submitted declarations | Theorem proofs | Additional recursors |
|---|---:|---:|---:|
| [Marked equivalence](reduction-replay.log) | 613 | 458 | 8 |
| [Input equivalence](criterion-replay.log) | 1,459 | 1,150 | 25 |
| [Arithmetic](scalars/scalar-replay.log) | 1,481 | 1,167 | 26 |
| [Finite example](obstruction/counter-replay.log) | 153 | 64 | 5 |
| [Main graph](projection-replay.log) | 10,836 | 8,354 | 105 |

The [module check](module-check.log) verified 58 local theorems and seven definitions in 18 files. In the main graph, 5,785 proofs occur in recovery, 464 additional proofs occur in other abstract results, and 2,105 more occur in the extended check with model constructions and examples. The separate arithmetic and finite-example checks add 47 distinct theorem names, bringing the combined paired recording inventory to 8,401. The [supplementary list](paired-extra.json) includes 5,786 proofs, of which 5,739 already occur in the main graph.

The proof counts overlap. Each replay starts with zero declarations, zero imports and trust level zero, and rejects a deliberately corrupted proof. Elaboration uses prebuilt predecessor objects. The replay checks only the actual proof dependencies. It rejects proof holes, axioms, quotient primitives, unsafe declarations, Mathlib and the excluded family-search dependencies. Excluded modules may occur earlier on the elaboration path. The abstract graph also bars the constructed field models.

The [main inventory](paired-inventory.md) retains the type of every recorded main theorem, including its hypotheses. The [separate scalar audit](scalars/scalar-replay.log) excludes `Nat`, `Bool`, the two cubic formulas, final solution, temperature, history recordings and concrete models. The full recovery uses natural numbers and Booleans for other purposes, including path lengths, recording depths and the choice of face. The [supplementary replay](paired-extra.log) checks recording for the independent scalar and finite-example proofs as well. The [old ledger](historical-statements.md) has 2,435 outstanding names of 7,343. It grants no new historical credit for this work.

### Rechecking

Run `python3 -B check_reading.py` to check the saved evidence offline. Live verification requires the Lean 4.29.1 toolchain, the predecessor paths in `lean_path.txt`, and the earlier reports for the history step. From this directory run

```sh
ulimit -s 65520
python3 -B check_modules.py
python3 -B replay_reduction.py
python3 -B replay_reduction.py --criterion
python3 -B replay_scalars.py
python3 -B obstruction/replay_counter.py
python3 -B replay_extras.py
python3 -B replay_reading.py
python3 -B check_reading.py --history
```
