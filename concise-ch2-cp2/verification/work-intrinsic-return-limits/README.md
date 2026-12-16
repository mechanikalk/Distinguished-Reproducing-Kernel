# What would reproduce all of the comparisons?

The [two examples](ReturnLimitJoint.lean#L101) show a precise gap in the existing law. Along a strictly increasing sequence of compact radial quadrances, **every finite list of probes can eventually get all its final answers from the same reading**. Yet there is **no single value** giving all the final answers across the whole plane. Each example has the marked return law, uniform unit, skew phase, square roots, thermal response and growing finite states. The doubled unit occurs as a compact entry in only one example.

The new results isolate a candidate condition on the compact table. I kept it separate from the current datum. It would give at most one class of full solutions. A solution satisfying this condition has yet to be constructed in this development.

## A comparison test for a whole increasing history

Choose the origin recovered from the compact incidence. The readings from this origin are compact quadrances. In a recovered frame they cover \([0,1)\) on the self-adjoint scalar line. Allow the unit \(1\) as a possible endpoint and upper probe. All comparisons below use the order derived from the incidence.

At stage \(n\), a collection \(S_n\) of actual readings has a largest member. Every reading persists into the next stage, and the next stage contains a reading strictly greater than every previous one. The [test](ReturnLimitProfiles.lean#L50) asks for a single admissible value \(a\) reproducing the answers at **every** upper probe \(b\) at once,

\[
    a\le b \quad\Longleftrightarrow\quad
    \forall n\;\forall z\in S_n,\quad z\le b.
\]

The new requirement here is the simultaneous representation of a whole sequence. The formula does not require a particular physical history to visit every point. Growth of a state may add relationships while leaving its largest radial reading unchanged. The test quantifies over all collections with the stated properties, without asserting that every evolution must have strictly increasing maxima.

[Finite prefixes](ReturnLimitReturn.lean#L91) of strictly increasing single readings give the same test. In the other direction, the maxima supply the sequence in a frame. The [transport proof](ReturnLimitProfiles.lean#L64) handles multiple names for one point. The [joint version](ReturnLimitJoint.lean#L49) also requires \(a\) to occur in both unit columns,

\[
        K_+(x,e)=a=K_-(y,e).
\]

For accepted solutions this [adds no further restriction](ReturnLimitJoint.lean#L59). The two inputs can differ.

## Selection and arithmetic

* The [equivalence](ReturnLimitTable.lean#L63) is with the restricted completeness test of the [preceding package](ReturnCompletion.zip). That test asks for least upper bounds of inhabited bounded sets of generated scalars with membership decided at every generated point. Bounds live on the self-adjoint line.
* [Strict increase suffices](ReturnLimitStrict.lean#L53). Given a sequence that sometimes stays flat, add a strictly rising bounded sequence, take both upper bounds and [subtract](ReturnLimitSum.lean#L61). [Rescaling](ReturnLimitScale.lean#L86) puts the sum in the radial window. [Running maxima](ReturnLimitRecover.lean#L96) then handle general bounded sequences. The [listing](ReturnLimitListing.lean#L50) concerns only generated scalars. The earlier constructed tower supplies those scalar codes.
* Under the test, every self-adjoint scalar has a [self-adjoint cube root](ReturnLimitCube.lean#L154). To refine a positive candidate \(x\) for target \(t>0\), use two nonnegative roots \(r^2=t/x\) and \(w^2=xr\). [Order comparisons](ReturnLimitCubeOrder.lean#L78) give \(x<w<r\) and \(w^3<t\) when \(x^3<t\), with inequalities reversed when \(x^3>t\). The separator from the bound therefore has cube \(t\). No polynomial continuity theorem or analytic field is supplied.
* The [two unit columns](ReturnLimitColumn.lean#L65) attain all self-adjoint scalars, including the doubled unit. The reciprocal convention gives zero at the pole. The result concerns self-adjoint outputs. It does not assert the existence of cube roots of arbitrary nonreal scalars.
* [Classification](ReturnLimitTable.lean#L74) identifies any two passing solutions up to a correspondence preserving the unit, operations, both kernels, quadrance and spread. It allows symmetries and repeated names. The identification with the classical analytic CH²/CP² spaces remains open.

## What the logic contributes

Let \(R\) mean that the table [represents the answers](ReturnLimitSplit.lean#L49) whenever for each probe \(b\) the proposition “every reading is at most \(b\)” has already been decided. A decision means a proof of the proposition or its negation. It need not give an algorithm. Two [equivalences](ReturnLimitSplit.lean#L102) hold for every solution of the current law.

| Requirement | Equivalent conditions |
| --- | --- |
| Exact simultaneous answer for every increasing history as above | \(R\) and weak limited omniscience |
| Least upper bounds for arbitrary inhabited sets of compact radial readings | \(R\) and weak excluded middle for all propositions |

Weak limited omniscience here means that for every \(P(n)\) with \(P(n)\lor\neg P(n)\) at each natural number \(n\), one has
\[
  (\forall n,\neg P(n))\ \lor\ \neg(\forall n,\neg P(n)).
\]
The second branch need not supply an index. [Two possible values](ReturnLimitBinary.lean#L48) suffice to reveal this logical cost. Start with zero. For each test, append a fixed positive reading on success and zero on failure. Taking the bound amounts to deciding whether all the tests fail. The proof for strictly rising readings uses running maxima and the strict increase argument above. There is also a [direct proof](ReturnLimitLogic.lean#L122) from the restricted test with a generated listing.

The equivalences do not assert independence. They expose exactly how far the two tests go when the geometric representation condition \(R\) holds. Neither principle has been declared as a Lean axiom.

## Why every finite test can succeed

The [interval construction](ReturnLimitAvoid.lean#L58) starts between zero and one half. At each stage it retains the middle third of a gap avoiding the current finite batch of radial readings. The left endpoints increase strictly. A probe that has been processed lies below the new interval or above it. From that stage onward its comparison with every later left endpoint gives the same answer.

In an exhaustive history of finite states, every radial probe eventually occurs. The unit always bounds the sequence. A [single reading](ReturnLimitFinite.lean#L69) therefore gives all the final answers on any prescribed finite batch of admissible probes. The [history theorem](ReturnLimitHistory.lean#L60) places the input, output, origin, unit and probes together in a finite state and every later state. This index can depend on the batch. No admissible endpoint gives the answers simultaneously on the entire plane. In particular, [even \(R\) fails](ReturnLimitJoint.lean#L77). This is a failure of representation after every individual comparison has been decided.

Conversely, if the new test holds, the [escape theorem](ReturnLimitEscape.lean#L49) constructs an actual reading missed by any countable schedule of finite batches. It is also absent as a point name. With the stated marked hypotheses, [one legal successor](ReturnLimitGrowth.lean#L50) can include it, both kernel witnesses and the joint quadrance. Even the values emitted by all ordered pairs within any one scheduled batch miss it. The theorem proves that this step is possible. It does not prescribe the evolution or require the full plane to be countably exhausted.

## Proof audit and open questions

[Finite recording](ReturnLimitRecord.lean#L49) includes the formulas, the comparison theorem, the logical split, recovery of the doubled unit and the recording equivalences. The hypotheses of the recorded implications remain visible. Lean's inference rules still do the verification.

The [inventory](limits-inventory.md) lists 63 new theorems and 14 definitions in 25 modules. Every new declaration has an empty axiom list. The [input definitions](limits-inputs.md) expose the geometric test. The [kernel replay](limits-replay.log) checked 9,379 submitted declarations including 7,132 proofs, plus 102 generated recursors. The checking environment starts empty at trust level zero. A corrupted proof was rejected. The dependency checks exclude Mathlib, quotient primitives, opaque declarations, placeholders, propositional extensionality and classical choice. No classification by families is assumed.

The [audit](limits-audit.json) includes full signatures and overlapping dependency sets.

| Key | Count | Scope |
| --- | ---: | --- |
| basis | 93 | The compact table test |
| plain | 93 | The test with individual answers supplied |
| direct | 6,827 | Dependencies of 64 new declarations independent of concrete field models |
| weak | 6,808 | Logical cost, finite agreement, failure of representation and the column theorem |
| chain | 8,104 | Sequence equivalence, unrestricted logical split and legal growth |
| readings | 8,095 | Classification and common outputs under the test |
| operators | 9,248 | Two actual examples and finite recording |

The [historical ledger](limits-history.json) retains 4,908 of 7,343 statements. The other 2,435 historical statements remain unresolved. The present work neither changes the original return law nor proves that preservation and a consistent unit force its specific motion and observation rules. The two examples rule out deriving the new simultaneous representation condition from the present law alone. A further physical argument would have to distinguish the intended state from those examples.

Run the offline inventory and archive checks with

~~~sh
python3 -B check_limits.py
~~~

Fresh elaboration uses Lean 4.29.1 and the compiled predecessors on the [recorded search path](lean_path.txt). Kernel replay builds a new empty environment.

~~~sh
ulimit -s 65520
python3 -B replay_limits.py
~~~
