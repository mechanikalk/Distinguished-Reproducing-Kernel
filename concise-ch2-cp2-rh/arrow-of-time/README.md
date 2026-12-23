# Arrow of time

[Starting relation and return laws](../README.md#what-is-given) · [Order](#order-without-a-stage-number) · [Recovery](#recovery-without-names) · [Verification](#check-the-proofs)

Can the order of two stages be read after their step numbers are hidden? For stages generated from the same unit by paired evaluation, **one new answer is enough**. If the second stage answers a test the first cannot answer, the second is later. Every next stage has such a test.

The title refers to this intrinsic order. The results concern the specified history. They leave open whether the datum singles out this history as physical evolution or fixes a clock.

## Two results from the same input

| Question | General theorem | Closed example |
| --- | --- | --- |
| Which stage came later? | [Order and growth](ThermalFeedbackComparison.lean#L91-L129) | [Distinct feedback outputs](ThermalFeedbackComparison.lean#L177) |
| What can the relationships recover? | [Reconstruction](ThermalReconstruction.lean#L298-L347) | [Recovered kernels](ThermalReconstruction.lean#L399) |

Both statements use the [three clauses of polar_select](../particle-return/proof/InternalSelection.lean#L5770-L5775). One entry holds. Every entry must return exactly through the specified simultaneous projections. At each unit and each position in its direction a single table must reproduce the local readings for **every** table with the same views. [The input guide](../README.md#what-is-given) spells out the quantifiers.

Both theorems establish the existence of a unit and apply at every self-related point. The intermediate lemmas take already derived geometric data as arguments. Neither main theorem asks for a field, a clock, a kernel, a growth law or a distinguished point as an additional input.

### Order without a stage number

Given a collection $U$, take the compact comparisons between its rows. [Match](ArrowMeasurements.lean#L296) the compact diagonal of each row to every partner row in the open ball with that diagonal. Include the partner comparisons between all these matches. Their union is [the operation $F(U)$](ArrowPaired.lean#L285). It has no clause inserting the old collection.

The development specifies two iterations. Only the second appears in the order comparison.

| Construction | Initial collection | Next collection | How old rows survive |
| --- | --- | --- | --- |
| [RetentionAfter](ArrowHistory.lean#L319-L330) | The blank row in the definition of $H$ | [Old rows together with the outputs](ArrowMeasurements.lean#L301) | Included by definition |
| [PairedAfter](ArrowPaired.lean#L345) | The unit row | $F(U)$ alone | [Proved for generated stages](ArrowPaired.lean#L388) |

A nonempty collection [produces the unit](ArrowPaired.lean#L301). From the unit, the paired rule [produces the blank by the third replacement](ArrowPaired.lean#L319). The two histories [have the same union](ArrowPaired.lean#L671). This explains why the name `ReachedRows`, defined using retention, appears in a theorem about pure replacement.

For every paired stage the proof exhibits [a fresh row and a test distinguishing it](ArrowPaired.lean#L401). The [comparison](ThermalFeedbackComparison.lean#L105-L114) gives an exact test on any two generated stages $U,V$.

$$
(\exists z,\ z\in V\land z\notin U)
\iff F(U)\subseteq V
\iff \text{some test has an answer in }V\text{ and none in }U.
$$

The test uses [LabelMate](ArrowHistory.lean#L115), which [amounts to contact or two blank rows](ArrowHistory.lean#L134). To certify a new answer, exhibit a successful row in $V$ and show that **no** row in $U$ succeeds at that same test. This is a logical equivalence with the stage indices hidden. It leaves the question of a finite search algorithm open. The next stage is the least generated stage with a new row. The [union of all stages](ArrowPaired.lean#L671) is the [least nonempty fixed collection](ArrowPaired.lean#L430).

If the current peak squared radius is $r$, the two faces give the same peak output $d=(1+r)^3$. The next peak squared radius is $d^2$. Feeding $d$ into the unit column and onto the diagonal gives [distinct outputs](ThermalFeedbackComparison.lean#L22). For example, at $r=1$ the new peak output is $8$. The next unit-column value is $729$, while the diagonal gives $274625$. These decimal values illustrate the internal equations.

### Recovery without names

Let $H$ be the union of reached rows. Keep only [the relation](ThermalReconstruction.lean#L20)

$$
T(x,y,z)\iff z\in H\ \land\ \forall U,\ (x\in U\land y\in U)\Rightarrow z\in F(U).
$$

Equivalently, retain $H\cap F(\{x,y\})$ for each unordered pair, allowing $x=y$ for the singleton test. Take the two-element collection as $U$ in the displayed test. Conversely, [monotonicity](ArrowPaired.lean#L290) carries such an output to every larger input collection. Both inputs range over **all original positions**, including positions outside $H$.

[One pair suffices to account for each emission](ThermalReconstruction.lean#L29). There may be many such pairs. When the partner face emits an output, each of its two matched rows has a compact source. Consequently $T$ recovers exactly $H\cap F(U)$ for any $U$ and the entire next collection for every paired stage. The observation forgets the emitting face, the input order and the printed names. It preserves the ability to use an output as a subsequent input.

1. [Identify the unit and blank](ThermalReconstruction.lean#L45). Unit representatives occur at every singleton. Among reached rows, the blank alone has only these common outputs on its singleton.
2. A blank cannot come from a compact diagonal or from the matched partner rows inside the open ball. A pair producing a blank therefore detects compact contact, `Links K`. [Normalizing this contact by ContactLevel](ThermalReconstruction.lean#L367-L374) gives the original relation $Q$. The `PathCompact` and `PathPartner` formulas recover both kernel graphs pointwise. The reconstructed relation satisfies the original three clauses.
3. [Indistinguishability](ThermalReconstruction.lean#L110) agrees exactly with equality of original rows. A [correspondence preserving and reflecting the triples](ThermalReconstruction.lean#L258) covering every position on both sides carries both reconstructed tables even when there are duplicate representatives.

If inputs are also restricted to $H$, the [restricted theorem](ThermalReconstruction.lean#L155) recovers compact contact on $H$. Reconstruction of the entire ambient space from this smaller observation, or from a list of stages alone, remains open.

## Check the proofs

From `concise-ch2-cp2-rh/arrow-of-time`, the following commands use Python 3.11 or later. They do not start Lean.

```sh
python3 -B check.py --saved
python3 -B check.py --show PairedAfter ReachedRows ContactLevel PathCompact PathPartner
python3 -B check.py --why thermal_feedback_from_datum thermal_pair_blank
python3 -B check.py --why thermal_rebuild_from_datum rball_avoid
python3 -B test_check.py
```

The [saved check](check.py) checks source fingerprints, the full printed types of both results and both witnesses, and the recorded dependency graph. [The local record](audit/local.json.gz) covers the 221 declarations in this package and uses the [shared record](../abc-internal/support/ledger.json.gz) for earlier declarations. `--show` prints declarations with shortened names. All local types and definition bodies are printed without depth elision. Some earlier definition bodies in the shared record contain `⋯`. The display flags each such abbreviation. The kernel checks the original terms. `--why` follows a shortest path through types and proof terms. A reference in a type can suffice for such a path.

### Run Lean

```sh
python3 -B check.py --replay
```

Running `check.py` with no flag also starts replay. The checker uses the [shared runner](../abc-internal/audit/runner.py) and its pinned macOS arm64 Lean 4.29.1 executable. The default path is `~/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean`. Set `MODULAR_LEAN` to its absolute path if installed elsewhere. Compare `shasum -a 256` on the executable with `b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997`. Matching the version string alone is insufficient. The hash covers the executable only. Its dynamically linked libraries remain part of the trusted installation. On other platforms use the saved check for inspection.

The [guard](../abc-internal/audit/lean_guard.py) requires a readable process list. It waits for the shared lock and stops on conflicting unguarded Lean or Lake processes. The checker sets a 7,500 MiB allocation and resident memory ceiling and uses one worker. The temporary build uses the existing [foundation](../abc-internal/support/terms.gz) and [loader](../abc-internal/audit/Load.lean). It needs no network or Lake project. No abc theorem enters either proof.

[Replay](audit/Replay.lean) compares the actual binder domains with `polar_select`, checks that all local declarations are used and replays 3,510 general declarations from an empty environment at zero trust. A second replay checks 6,746 declarations including the two closed examples. Only the examples use native naturals and the earlier field model. The checker also substitutes an invalid proof for each general theorem and checks rejection. Finally it compares the newly printed statements, definition bodies and dependency lists with the saved record. The verifier depends on Lean's kernel and type theory.

The four Arrow modules collect the required earlier geometry and thermodynamics declarations. Sources include the [return arithmetic](../../concise-ch2-cp2/verification/work-intrinsic-return-row-order) and [thermodynamics at 64f7a1f61](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/tree/64f7a1f6195fc3f0bc9d03019079cecaf38140c9/concise-ch2-cp2-rh/thermodynamics). The shared foundation was already present at `f9042a371`. The published mathematical statements match [Arrow of time at 44fe2df4b](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/44fe2df4b87d875f2f9dc33755502a9ff7396f6b).
