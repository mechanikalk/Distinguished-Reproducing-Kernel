# What does the thermal threshold select?

**Both constructed solutions have a unique nonempty radially closed fixed state, the same sharp threshold for cooling at every represented scale and the selected cubic kernel formulas. Their full kernels are still inequivalent.** One can emit \(1+1\) and the other cannot. The [closed theorem](ReturnHalfRecord.lean#L52) now proves all these facts about the same two examples.

There is a more specific failure than the missing value. In **each** example there is a nested family of intervals with these two properties.

* For every finite request, the same value strictly inside all requested intervals occurs in the unit column of each kernel. It is also a quadrance read at the same point by both tables. The inputs and output, the quadrance witness, the origin, the unit and all requested endpoints [occur together in a finite state and persist](ReturnHalfTrials.lean#L66). The witnesses may depend on the request.
* Every candidate point of the entire plane has [a particular interval in the family that excludes it](ReturnHalfMiss.lean#L49). No point answers every request simultaneously, even allowing endpoints.

The unique radial fixed state is a statement about subsets of one table. The open selection problem compares different tables. The two results coexist.

## What cooling supplies

For the compact kernel \(K\), the radial update retains a subset, adds comparisons of pairs inside it, and takes the radial downward closure. The earlier predicate Range.Unique asserts that all inhabited fixed subsets of this update agree. It concerns this specific update.

Use the order and midpoints recovered from incidence. A family starts at \([0,1]\), is nested by inclusion, and contains one half of every member. The following three tests refer to every such family.

| Test | Meaning |
| --- | --- |
| [Existence](ReturnHalfBase.lean#L47) | At least one point belongs to all the intervals. |
| [Uniqueness](ReturnHalfBase.lean#L51) | Any two points belonging to all the intervals agree. |
| [Finite separation](ReturnHalfTests.lean#L48) | Given a common point and a distinct rival, some particular interval excludes the rival. |

In an accepted frame, [uniqueness](ReturnHalfSeparation.lean#L50) is equivalent to there being no fixed scalar above all the unit marks \(0,1,2,\ldots\). [Finite separation](ReturnHalfSeparation.lean#L69) is equivalent to each self-adjoint scalar admitting a particular bounding mark. The latter supplies a witness. The distinction matters in constructive logic.

The proof uses the reciprocal of a width. Each halving doubles its mark. By [induction on the marks](ReturnHalfSpan.lean#L48), for every mark a chain contains an interval whose reciprocal width reaches or exceeds it. The reciprocal gap between two distinct survivors would bound all marks. For the converse, the [intervals from zero to the reciprocals of positive marks](ReturnHalfZero.lean#L49) contain zero. The reciprocal of a bound on every mark would be a second survivor.

[Finite separation is exactly radial uniqueness](ReturnHalfFrame.lean#L49), including when a solution uses multiple names for some rows. The [thermal equivalence](ReturnHalfSeparation.lean#L93) for positive denominator index \(b\) reads

\[
 \mathrm{rg\_decays}(K,e,f,a,b)
 \quad\Longleftrightarrow\quad
 \text{finite separation}\ \land\ b<a.
\]

The earlier temperature notation is \(T=b/(2a)\) for \(a>0\), so the threshold is \(T<1/2\). The all-scale test quantifies over nonnegative values represented by the chart. Testing only natural marks is weaker. These results concern the formal shell response. They do not identify a cosmological time evolution or a physical length.

## What is left for reproduction

With radial uniqueness established, the [remaining incidence condition](ReturnHalfBridge.lean#L104) requires only existence. It has no separate scalar field, counter, unit, origin, kernel pair or uniqueness input. The earlier package's unique intersection property [then follows](ReturnHalfFrame.lean#L67). The [conditional classification](ReturnHalfSelection.lean#L79) matches the full signed tables, operations and measurements. This proves at most one class of solutions meeting both requirements. We do not yet have an example meeting both.

The [equivalent formulation on the two tables](ReturnHalfFinite.lean#L47) asks for a shared value in their unit columns, with different inputs allowed. Whenever every finite request has a shared interior answer, a shared value must meet every closed interval. The [proof of equivalence](ReturnHalfSelection.lean#L48) assumes an accepted native compact frame and radial uniqueness. This condition is proposed separately from the existing law.

Why finite requests work even over an incomplete line is important.

1. [A finite batch](ReturnHalfFinite.lean#L59) has a member of the chain inside all requested intervals. For the empty batch the initial interval suffices.
2. On \([0,1]\), [the change in a cube](ReturnHalfCubeGap.lean#L48) is at most three times the change in the input. To find a cube between \(a<b\), bisect to maintain \(x^3\le a<y^3\). The bound by unit marks [gives an interval](ReturnHalfShort.lean#L53) with \(3(y-x)<b-a\). Thus \(a<y^3<b\). This [density argument](ReturnHalfDense.lean#L52) never needs a cube root of \(a\) or \(b\).
3. [Both kernel columns](ReturnHalfColumns.lean#L49) can supply this positive cube. The [joint reading](ReturnHalfReply.lean#L49) realizes it also as a compact quadrance. The [two examples](ReturnHalfRecord.lean#L52) have the required bounds by the [first](ReturnHalfFirst.lean#L51) and [second](ReturnHalfSecond.lean#L75) field constructions.
4. Against any list of points one can [test each candidate twice](ReturnHalfAvoid.lean#L65), retaining the half away from it. The second step handles equality at the previous midpoint. This gives a chain with a specific finite exclusion for every listed point. In particular, existence alone [produces a point missed by any list](ReturnHalfEmpty.lean#L82).

## Logical cost

The [logical equivalence](ReturnHalfLogic.lean#L69) on accepted solutions is

\[
  (\text{existence for all chains}\land\text{radial uniqueness})
  \quad\Longleftrightarrow\quad
  (\text{unique intersection for all chains}\land\mathrm{LPO}).
\]

Here LPO is the limited principle of omniscience for a pointwise decidable predicate on the natural numbers. It gives either a proof that every test is negative or a particular positive index. The weaker principle in the previous package only negates the all-negative case. [The witnessing argument](ReturnHalfSearch.lean#L49) uses a path which moves right on a positive test. If the common point differs from zero, finite separation supplies an interval excluding zero, so some right move occurred in that finite prefix. The reverse argument uses LPO to find a bounding mark. No instance of LPO is postulated or proved unconditionally.

[Recording](ReturnHalfRecord.lean#L66) includes the thermal and logical equivalences with their hypotheses. The [earlier package](ReturnBisection.zip) contains the proofs relating the intersection test to radial order completeness.

## Verification

The [inventory](halving-inventory.md) lists 68 new theorems and 12 definitions in 31 modules. These are local definitions and tests. The existing return law is unchanged. All 80 declarations have empty axiom lists. The [replay](halving-replay.log) checked 9,428 submitted declarations including 7,177 proofs plus 102 generated recursors, for a total of 9,530 declarations, starting in an empty environment at trust level zero. The replay rejected a corrupted proof. The counts describe the dependencies reached by this package. They are not cumulative totals of the previous packages.

The [tests](halving-inputs.md) for the relation, the columns and separation use no imported arithmetic, Nat or Bool. They use Lean logic and equality and quantify over relations. Proofs of comparisons with numbered histories do use natural-number induction. The [audit](halving-audit.json) includes the following overlapping sets of dependencies.

| Key | Count | Scope |
| --- | ---: | --- |
| basis | 53 | Incidence, column and separation tests |
| plain | 31 | The two bounds on unit marks |
| direct | 7,213 | The 68 new declarations independent of concrete model namespaces |
| weak | 7,172 | Logical and thermal equivalences |
| chain | 6,809 | Finite replies and failure on a listed history |
| readings | 8,246 | Conditional selection and the column equivalence |
| operators | 9,256 | Concrete counterexamples and finite recording |

The checks reject Mathlib, classical choice, propositional extensionality, quotient primitives, opaque declarations and placeholders. The finite reply and failure proofs are also checked to exclude the earlier completeness tests and the new search principle. The [historical ledger](halving-history.json) retains 4,908 of 7,343 statements. The new results leave 2,435 of those earlier statements outstanding. They do not establish axiom-free reconstruction of every proposition, nor the identification with the analytic complex ball.

Offline integrity and inventory check

~~~sh
python3 -B check_halving.py
~~~

Fresh elaboration requires Lean 4.29.1 and the compiled predecessors on the [recorded search path](lean_path.txt). The kernel replay then starts in a new empty environment.

~~~sh
ulimit -s 65520
python3 -B replay_halving.py
~~~
