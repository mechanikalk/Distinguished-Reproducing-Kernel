# Selecting the recurrent scale from the table

This extends [the two adjoint signs](GROWTH.md) with 28 Lean theorems in seven modules and no new source definitions. The main calculation starts with ordinary return at marks \(e,f,o\). The table \(K(x,y,d)\) has two point arguments and a label. Its diagonal fibre at \(d\) consists of the \(x\) for which \(K(x,x,d)\). In the proofs \(T_t\) exchanges the two recovered coordinates and scales by \(t\).

## One scale survives the visibility test

[FibreScaleSelection](FibreScaleSelection.lean) proves selected_scale. Consider a nonempty set of points away from the origin. Require the following simultaneously.

* From every point there is at least one step \(x\mapsto T_t x\) within the set, using a scalar with \(K(t,t,d)\). Both the scalar and the representative may vary between steps.
* Every diagonal label of the points belongs to some finite stage of comparison history generated from \(o\). The stages are allowed to differ. At a single fixed resolution mark every one of those labels meets the existing History.Visible test.

There is exactly one eligible \(d\). It satisfies \(K(e,e,d)\), while \(K(o,o,e)\). The recovered additions give \(2=e+e,\ 4=2+2,\ d=4+4\). The **squared norm of the multiplier is one**, and **eight is the cubic diagonal label**. The unit's relative weight at integer inverse-temperature index \(n\) is \(1/d^n\). These are internal units. The theorem does not select an external length, physical energy or time interval.

The test requires neither a period nor a return to a stipulated point. Ordinary return supplies a witness at the selected scale, using the exchange at the unit. At that scale each eligible scalar preserves all ordered comparison labels. The live point set need not be finite. The hypothesis about generated history concerns its diagonal outputs, not arbitrary bounded points of the plane.

### Proof

1. [FibreRadius](FibreRadius.lean) shows that a common diagonal class gives a common squared norm \(a\). The squared radii of successive points obey \(q_{k+1}=a q_k\). For a nonempty finite path the invariant is \(q_0+a s=s+q_n\), where \(s=q_0+\ldots+q_{n-1}\). Anisotropy makes \(s\ne0\) if the start is nonzero. A repeated diagonal gives \(q_0=q_n\), hence \(a=1\). The proof uses the induction principle for reachability.
2. [FibreThermal](FibreThermal.lean) uses the recovered reverse order on relative responses. Agreement of a single response at a common positive represented temperature forces equality of the two diagonals. No limiting or continuity argument is required.
3. [FibreEscape](FibreEscape.lean) shows by finite insertion induction that a different scale with continuing live steps can reach a diagonal outside every finite list of radial labels. Every generated label visible at one fixed mark is already in one finite history stage by [visible_old](../work-intrinsic-retained-state/HistoryResolution.lean). This contradicts escape. The proof makes no infinite sequence of choices.

## The remaining symmetry question

A reversal simultaneously carries the full table and preserves labels upon exchanging the two arguments. [FibreReversal](FibreReversal.lean) recovers \(x^*=y\) exactly when every such reversal sends \(x\) to the same \(y\). Opposites are detected by a central involution moving the row.

[FibreMatch](FibreMatch.lean) gives a test mentioning no marks. In one and the same diagonal fibre find a point fixed by every reversal and a point sent to its distinct opposite by every reversal. One such match is equivalent to an orthogonal pair of reversed outputs. One match gives the corresponding fixed representative for every opposite pair. A fixed representative in **every** diagonal fibre is equivalent to the broader fixed-root condition.

For an individual opposite direction, persistence_iff shows that continued live action with visible generated diagonal labels is equivalent to normalization of that very direction. In recovered_cycle, the square is additive opposite and the fourth power is identity on rows. This follows at all points. Both quadrance and spread recover the same two orientations.

[FibreModels](FibreModels.lean) identifies the single match with the full mixed product and exact compact-table law in field models. The countable complex solution realizes it, with verified-bit and early membership. In the signed counterexample a diagonal label is fixed, every reversal preserves the whole fibre, and that fibre contains a nonzero opposite pair but no common fixed representative. Its label differs from the selected one. Consequently ordinary return, positive reproduction and expansion alone still leave a gap. Existence of a persistent **skew** direction has not been inferred from existence of a persistent exchange.

## Verification

After extraction to work-intrinsic-reversal-axis under the separate verification directory, run

```sh
python3 -B run_fibres.py --inventory
python3 -B run_fibres.py
```

The first command lists the new statements. The second includes the prior 19 modules, checks the predecessor fingerprints and runs the combined source and replay in memory. The replay excludes Mathlib, forbidden family suppliers, axiom declarations, partial and unsafe dependencies and quotients. Both reported intrinsic proofs also exclude field-model dependencies. Membership is recorded for the propositions with their hypotheses. It does not derive those hypotheses by registration.

```text
Replay input 754ca4f93f367d425dcf88f0fb18c671c42457ba1ba2f9bfe3a4c50d041736d2
Verified 94 declarations including 93 theorem roots in 26 modules
Replayed 14051 submitted declarations with 10372 proofs and 249 additional recursors
Recovery from persistent visibility uses 4922 terms and the scale theorem uses 2943 terms. Checked 14300 declarations at trust level zero.
Corrupted proof rejected
Verified 10372 verified-bit memberships each on the constructed table, on the countable complex model and universally under WholeComparison
Verified 10372 first-step and all radial fixed-state memberships each on the constructed table, on the countable complex model and universally under WholeComparison
```
