# Logical strength of the historical statements

The [proof supplement](Logic.lean) is inserted into the pinned historical input by [replay_legacy.py](replay_legacy.py). The results concern the same specified universe instances as the preceding package. Let H denote the conjunction of its 153 simplification statements, two search statements and eight other historical conclusions.

* `logical` proves that H is equivalent to 21 of the previous 24 literal helper statements together with double negation elimination for arbitrary propositions. This equivalence uses no propositional extensionality hypothesis.
* `lower` proves that H implies both double negation elimination and dependent function extensionality for small types. The former also gives excluded middle by `splitTruth`.
* `exactUnder` proves the converse **under the explicit additional hypothesis of propositional extensionality**. The proof uses that hypothesis as a parameter, never Lean's axiom of that name. Whether H implies propositional extensionality remains unanswered.

## How three literal premises were removed

Specializing the polarity statement 34 to a join of two constant masks at negative polarity yields 70. The dual specialization gives the positive Boolean conjunction law. For 35, apply those two laws to the two branches of the atom equality test, then compute the four Boolean pairs. The neutral laws for disjunction with False come from the same singleton list written as either an empty list followed by the singleton or the reverse.

For 111 the quotient is written as a product with an inverse. Double negation elimination supplies the split on zero, allowing the product rule 79 to apply. Inversion preserves a zero test by substitution in the zero case and by rule 1 on both sides in the nonzero case. In the other direction the earlier proof of double negation elimination uses 36 and 111. Thus replacing 111 by this logical principle is exact in the stated conjunction.

## Scope and checks

There are zero new unconditional historical proofs. Neither a record of a conditional theorem nor an empty axiom list discharges its hypotheses. The historical replay includes selected Mathlib declarations and primitive quotients. It is separate from the intrinsic geometry.

Two replays of the [combined Lean input](legacy-input.txt) reproduced the [audit](legacy-audit.json) and [log](legacy-replay.log) byte for byte. Each kernel started with no imports at trust level zero and checked 7,381 declarations including 4,502 submitted proofs. All 17 roots had empty axiom lists. The negative controls rejected corrupted proofs for all 14 new theorem roots. The 163 historical type comparisons succeeded and none of the corresponding historical proof constants entered the replay.

The `upper` proof reaches 347 declarations and contains no primitive quotients or opaque declarations. The combined equivalence `exactUnder` reaches 2,492 declarations, including primitive quotients and two opaque real-number definitions. The checks include three ways of recording the submitted proofs under their original hypotheses.

The offline check needs the pinned archive in the parent folder. A fresh kernel replay uses the same historical Lean installation and source hashes as its predecessor.

```sh
python3 -B check_legacy.py
ulimit -s 65520
python3 -B replay_legacy.py
```
