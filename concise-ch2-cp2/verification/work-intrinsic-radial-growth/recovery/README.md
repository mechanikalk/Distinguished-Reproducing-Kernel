# Historical statements depending on quotient soundness

[Theorem list](recovery-index.md) · [Kernel input](recovery-input.txt) · [Replay log](recovery-replay.log) · [Audit](recovery-audit.json)

## Which types remain?

The dependency survey starts with the 2,271 historical names whose types were unresolved. It follows the recorded dependencies of the original types after replacing the earlier repaired proof bodies. The counts below describe the current dependencies. A different proof or definition could change them.

| Remaining dependencies reached by the type | Statements |
|---|---:|
| None, with their proofs still open | 8 |
| Quotient soundness alone | 27 |
| Quotient soundness and propositional extensionality | 24 |
| All three standard axioms | 2,212 |

## Two checks of each statement

The [21 selected statements](recovery-index.md#conditional-kernel-replay) include 18 defining equations and three arithmetic proofs. The equations concern diagonal products and their domain, projective points and frames, matrix liftings, sign conventions and related coordinates. The three [new proofs](Additive.lean) use rational Cauchy representatives for additive cancellation, the zero laws and negating zero. This recovers compatibility of the two sign definitions, the literal standard frame and the scalar identities in the projection coefficient test.

* **Historical names and types.** Begin with a fresh replay of the repaired support, then extend this environment with the original quotient soundness declaration and replay the affected declarations. The kernel checks the original types and universe parameters. Each of the 21 original conclusions has precisely `Quot.sound` in its resulting axiom list. The old choice and propositional extensionality dependencies of the three arithmetic proofs are absent.
* **Conditional proofs without axiom declarations.** Starting again from the repaired support, [the translation](Discharge.lean) passes a proof argument at every occurrence of quotient soundness, including dependencies of the types. Dependent definitions, opaque terms and proofs acquire matching arguments. This goes through the original operations on Cauchy classes. All 21 translated theorems have empty axiom lists. [Verification](Verification.lean) also checks rejection of a corrupted proof for each one.

For each of the 21 conclusions a single argument suffices at universe level 1. The translator changes 84 declarations, including three opaque ones. The [inverse check](Discharge.lean#L105) reinstates the original rule, removes the parameter applications and checks that each affected declaration recovers its prior type and proof or value exactly, after the specified proof repairs.

The translation retains an explicit hypothesis. It does not prove quotient soundness or validate the original unmodified names in the axiom-free replay. No historical theorem is credited. Six types in this group remain outside both checks. The earlier 17 conversion tests and 20 specializations are retained. Five auxiliary frame equations occur in both the conversion tests and the new group. Their counts should not be added.

## Audit

The conditional kernel replay starts with zero imports and trust level zero. Its 8,566 declarations include 5,301 theorems, with the original hypotheses retained by all three recording checks. It uses primitive quotients and historical definitions from Mathlib and Drk. The exact-type comparison is run separately and deliberately includes the one named axiom. The main geometry proof is independent of both checks.

From this directory, keep `../IntrinsicRows.zip` in place and use `python3 -B check_recovery.py` for the portable integrity check. To run Lean 4.29.1 against the original compiled workspace use

```sh
ulimit -s 65520
python3 -B replay_recovery.py
```
