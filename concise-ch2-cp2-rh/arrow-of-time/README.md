# Arrow of time

[Starting relation and return laws](../README.md#what-is-given) · [Order](#order-without-a-stage-number) · [Recovery](#recovery-without-names) · [Exceptional pair](#the-first-three-replacements) · [Symmetry](#symmetry-across-stages) · [Verification](#check-the-proofs)

Can the order of two stages be read after their step numbers are hidden? For stages generated from the same unit by paired evaluation, **one new answer is enough**. If the second stage answers a test the first cannot answer, the second is later. Every next stage has such a test.

A single report can lose information. Two different generated stages, however, always have different successors. The title refers to this intrinsic order. Whether the datum singles out this history as physical evolution or fixes a clock remains open.

## Five results from the same input

| Question | General theorem | Closed example |
| --- | --- | --- |
| Which stage came later? | [Order and growth](ThermalFeedbackComparison.lean#L91-L129) | [Distinct feedback outputs](ThermalFeedbackComparison.lean#L177) |
| What can the relationships recover? | [Reconstruction](ThermalReconstruction.lean#L298-L347) | [Recovered kernels](ThermalReconstruction.lean#L399) |
| Which facts survive a single report? | [Exceptional pair and recovery](SightReturn.lean#L86) | [Closed model](SightReturn.lean#L111) |
| What does the exception tell us about the order? | [One solution, two steps](ThermalObservability.lean#L22) | [First change of the partner test](ThermalObservability.lean#L136) |
| When does the blank first occur? | [All three first occurrences](ThermalThree.lean#L280-L373) | [First blank at step three](ThermalThree.lean#L376) |

Each general theorem takes the [three clauses of polar_select](../particle-return/proof/InternalSelection.lean#L5770-L5775). These require an entry, exact return under the specified simultaneous projections and a local return law quantified over all tables with the same views. [The input guide](../README.md#what-is-given) spells out the quantifiers. Each theorem proves a unit exists and gives its conclusion at **every** $e$ with $Q(e,e)$.

**To check that both arguments use the same solution**, start at [the joint proof](ThermalObservability.lean#L79-L94). Selection supplies the compact graph $K$ and partner graph $L$ at $e$. A scalar row $x$ lies on the line of $e$, expressed in Lean as `Aligned Q e x`. From that one solution the proof derives a frame, an origin $o$ and both graph equations. It applies [sight_at_origin](SightReturn.lean#L65) at that origin. The final `hs_member` records the proved conjunction.

Here is how to read the result with the three clauses in `given` and a proof `ee : Q e e`. The [closed example](ThermalObservability.lean#L147-L157) uses this pattern.

```lean
obtain ⟨o, K, L, origin, sol, proof, _⟩ := (thermal_sight_from_datum given).2 e ee
obtain ⟨laws, order, symmetry, exception⟩ := proof
```

The [first three parts](ThermalObservability.lean#L36-L45) cover observation, order and symmetry. The last part gives [the collision](ThermalObservability.lean#L46-L53), [the first step](ThermalObservability.lean#L54-L62), [the second step](ThermalObservability.lean#L63-L70) and [the feedback comparisons](ThermalObservability.lean#L71-L77).

### Order without a stage number

Given a collection $U$, take the compact comparisons between its rows. [Match](ArrowMeasurements.lean#L296) the compact diagonal of each row to every partner row in the open ball with that diagonal. Include the partner comparisons between all these matches. Their union is [the operation $F(U)$](ArrowPaired.lean#L297). It has no clause inserting the old collection.

Two iterations enter the main statements. The order comparison uses the second.

| Construction | Initial collection | Next collection | How old rows survive |
| --- | --- | --- | --- |
| [RetentionAfter](ArrowHistory.lean#L319-L330) | The blank row in the definition of $H$ | [Old rows together with the outputs](ArrowMeasurements.lean#L301) | Included by definition |
| [PairedAfter](ArrowPaired.lean#L357) | The unit row | $F(U)$ alone | [Proved for generated stages](ArrowPaired.lean#L400) |

`PairedAfter` quantifies over every predicate containing the initial stage and closed under the successor rule. Its count advances by adding the unit in the recovered arithmetic. The names $o,e,i,j$ in the joint theorem represent $0,1,2,3$ in $X$.

A nonempty collection [produces the unit](ArrowPaired.lean#L313). From the unit, the paired rule [produces the blank by the third replacement](ArrowPaired.lean#L331). The [exclusion proof](ThermalThree.lean#L251) shows why it cannot occur earlier. The two histories [have the same union](ArrowPaired.lean#L683-L694), called `ReachedRows`. The proof compares them via [an auxiliary iteration](ArrowHistory.lean#L24-L40), `OutputAfter`, which also reads the partner on actual contacts. For any collection containing the unit, this extra clause [contributes just the blank row](ArrowPaired.lean#L466-L483).

For every paired stage the proof exhibits [a fresh row and a test distinguishing it](ArrowPaired.lean#L413). The [comparison](ThermalFeedbackComparison.lean#L105-L114) gives an exact test on any two generated stages $U,V$.

$$
(\exists z,\ z\in V\land z\notin U)
\iff F(U)\subseteq V
\iff \text{some test has an answer in }V\text{ and none in }U.
$$

Three observations play different roles.

| Observation | What the observer can use |
| --- | --- |
| **Probe** $t\in U$ | Compare the two kernel readings at $(x,t)$ and $(y,t)$ for any scalar rows $x,y$. |
| **Answer** at $t$ | Some $x\in U$ passes [LabelMate](ArrowHistory.lean#L115) with $t$, meaning [contact or two blanks](ArrowHistory.lean#L134). The position $t$ may lie outside $U$. |
| **Trace** at $(x,y)$ | Keep each reached output forced by including both inputs in a collection. The next section gives the formula. |

For strict order it suffices to exhibit one position $t$ where $V$ answers and **no** row in $U$ succeeds. For [inclusion](ThermalSymmetry.lean#L121-L126) it suffices to compare answers at all table outputs. Both statements are logical criteria. They leave open how to search for a witness in finite time. The immediate successor is the least generated stage with a new row. The [union of all stages](ArrowPaired.lean#L683) is the [least nonempty fixed collection](ArrowPaired.lean#L442).

If the current peak squared radius is $r$, the two faces give the same peak output $d=(1+r)^3$. The next peak squared radius is $d^2$. Feeding $d$ into the unit column and onto the diagonal gives [distinct outputs](ThermalFeedbackComparison.lean#L22). For example, at $r=1$ the new peak output is $8$. The next unit-column value is $729$, while the diagonal gives $274625$. These decimal values illustrate the internal equations.

### Recovery without names

Let $H$ be the union of reached rows. Keep only [the relation](ThermalReconstruction.lean#L20)

$$
T(x,y,z)\iff z\in H\ \land\ \forall U,\ (x\in U\land y\in U)\Rightarrow z\in F(U).
$$

Equivalently, retain $H\cap F(\{x,y\})$ for each unordered pair, allowing $x=y$ for the singleton test. Take the two-element collection as $U$ in the displayed test. Conversely, [monotonicity](ArrowPaired.lean#L302) carries such an output to every larger input collection. Both inputs range over **all original positions**, including positions outside $H$.

[One pair suffices to account for each emission](ThermalReconstruction.lean#L29). There may be many such pairs. When the partner face emits an output, each of its two matched rows has a compact source. Consequently $T$ recovers exactly $H\cap F(U)$ for any $U$ and the entire next collection for every paired stage. The observation forgets the emitting face, the input order and the printed names. It preserves the ability to use an output as a subsequent input.

1. [Identify the unit and blank](ThermalReconstruction.lean#L45). Unit representatives occur at every singleton. Among reached rows, the blank alone has only these common outputs on its singleton.
2. A blank cannot come from a compact diagonal or from the matched partner rows inside the open ball. A pair producing a blank therefore detects compact contact, `Links K`. [Normalizing this contact by ContactLevel](ThermalReconstruction.lean#L367-L374) gives the original relation $Q$. The `PathCompact` and `PathPartner` formulas recover both kernel graphs pointwise. The reconstructed relation satisfies the original three clauses.
3. [Indistinguishability](ThermalReconstruction.lean#L110) agrees exactly with equality of original rows. A [correspondence preserving and reflecting the triples](ThermalReconstruction.lean#L258) covering every position on both sides carries both reconstructed tables even when there are duplicate representatives.

If inputs are also restricted to $H$, the [restricted theorem](ThermalReconstruction.lean#L155) recovers compact contact on $H$. Reconstruction of the entire ambient space from this smaller observation, or from a list of stages alone, remains open.

### The first three replacements

Write $C(x,t)$ for both kernel readings at $(x,t)$. At pairing value $p$ they are $(1+p)^3$ and $(1-p)^{-3}$, with a blank on the partner face at $p=1$. Equality of [cells](SightFacts.lean#L79) compares **every** output name on each face. Numbers below abbreviate equations in the recovered arithmetic.

The [collision](SightCollision.lean#L93) gives distinct scalar rows $a,b$ with $a+b=0$ and $ab=3$. Familiar complex notation would call them $\pm i\sqrt{3}$. At the unit, $C(a,e)=C(b,e)=(k,\ell)=(-8,-1/8)$. The theorem uses $a,b$ as ambient inputs. It does not establish that the iteration reaches them.

**What one report loses.** Can [one predicate of the two output labels](SightFacts.lean#L163-L172) read a fact about the pairing for every input pair and choice of output names in this solution? The [exact criterion](ThermalObservability.lean#L52-L53) is independence of representatives on scalar rows and agreement on $a,b$. For example, a report cannot tell whether the pairing is $a$. [Doubling the first input](SightReturn.lean#L55-L61) is reversible up to row agreement. Yet the original report alone [cannot predict](SightLoss.lean#L101-L116) the report after doubling or halving that input.

Write $U_0=[e]$, $U_1=F(U_0)$ $U_2=F(U_1)$ and $U_3=F(U_2)$. Here $[e]$ contains all representatives of the unit.

| Stage | What the comparisons establish |
| --- | --- |
| $U_0$ | Every available probe gives the same report for $a$ and $b$. |
| $U_1$ | The compact diagonal $h=K(e,e)=8$ is available. Comparing at $e$ and $h$ distinguishes **all** scalar rows. The row $k=-8$ is absent. |
| $U_2$ | Matched partner inputs for $h$ produce $k$. The test $\ell=-1/8$ now has an answer. The blank is still absent. |
| $U_3$ | The blank appears for the first time. Every representative of it persists thereafter. |

**Why the two probes suffice.** If two distinct scalar rows agree at the unit, their product must be three. If they also agree at $h$, the scaled pair must still have product three. That forces $h^2=1$, contrary to the [strict increase of squared radius](ThermalSight.lean#L35-L63). This comparison uses the first diagonal that the paired rule itself supplies. The [stage theorem](ThermalSight.lean#L68) equates separating the exceptional pair, separating all scalar rows, and having grown beyond the initial row. The inputs $a,b$ are scalar rows being tested. The probes belong to the generated stage.

**Why the second step matters.** The joint proof writes $V=U_1$ and $W=U_2$. It uses the same $\ell$ as in the collision.

1. [Absence](ThermalException.lean#L99-L110). The row $h$ is unique up to agreement at its peak squared radius in $V$. Its opposite $k$ would tie it, so $k\notin V$.
2. [Production](ThermalException.lean#L165-L207). The matched sphere for $h$ has squared radius $m=64/65$. The [sixth root](ArrowPaired.lean#L114-L121) satisfies $v^3=-1$ and the shift $A=1-v/2$ has squared norm $A A^*=3/4$. Since [the proof gives](ThermalException.lean#L121-L131) $m^2>3/4$, interpolation on that sphere supplies two matched rows with pairing $A$. The partner reading is $(1-A)^{-3}=-8$. Hence $k\in W$.
3. [Threshold](ThermalSymmetry.lean#L93-L117). Among table outputs the mate of $\ell$ is unique up to agreement. Every generated $U$ [lies inside $V$ or contains $W$](ThermalFeedbackComparison.lean#L50-L58). Having $k$ rules out the first case. Conversely $W$ already contains $k$.

$$
U\text{ answers at }\ell
\quad\Longleftrightarrow\quad k\in U
\quad\Longleftrightarrow\quad W\subseteq U.
$$

Every later stage answers too. The proof uses $\ell$ as a table output. Whether $\ell$ itself belongs to the generated history remains open here.

**Why the blank needs three steps.** The [first outputs](ThermalThree.lean#L26) all have the form $B^{-3}$ with $|B-1|^2\le 1/4$. This includes $8$ at $B=1/2$. Matched partner inputs lie inside the open ball, so only the compact face could return a blank at the second step. For two first outputs this would give $z=B\overline C$ with $z^3=-1$. Then $|z|^2=1$ and $s=z+\bar z\le 1$. The [distance identity](ThermalThree.lean#L137) gives

$$
|B-C|^2=1+|B-zC|^2+(1-s)\ge 1.
$$

The [disk forces equality](ThermalThree.lean#L190) and $B+C=2$. This is [impossible](ThermalThree.lean#L226) since $4=|B+C|^2=|B-C|^2+2s\le 3$. Retention excludes the blank at the earlier steps too. Combining this with [production at step three](ArrowPaired.lean#L331), the [general theorem](ThermalThree.lean#L280) gives an exact test for every generated stage $U$ and any representative $b$ of the blank.

$$
b\in U\quad\Longleftrightarrow\quad U_3\subseteq U.
$$

**What a singleton loses.** The two reached rows $h,k$ appear at different steps, yet [their individual output collections coincide](ThermalException.lean#L19), $F([h])=F([k])$. The [trace](ThermalReconstruction.lean#L20) also gives identical results on their two diagonals. Using $\ell$ as a second input distinguishes them. At $(h,\ell)$ the compact face returns the blank, so the trace includes it. At $(k,\ell)$ the raw cell gives $(h,0)$. Only the partner face gives a blank there, and the [matched open-ball inputs](ThermalReconstruction.lean#L85-L106) used by $F$ cannot produce it. Thus the trace excludes it.

### Symmetry across stages

[Order reflection](ThermalSymmetry.lean#L121-L139) gives $F(U)\subseteq F(B)\iff U\subseteq B$ for generated stages. Consequently different stages cannot have the same successor, even though the singletons above do. All collection equalities here mean agreement on membership.

A global action $R$ of either kernel is a total, onto relation respecting representatives for its kernel edges. It preserves every output label on the whole table. The [symmetry theorem](ThermalSymmetry.lean#L60-L90) proves three equivalent statements for any generated stage $U$.

1. $R$ carries $U$ into itself.
2. $R(e,e)$ holds.
3. Whenever $x$ is reached and $R(x,y)$ holds, $x$ and $y$ agree as rows.

The [anchor lemma](ThermalSymmetry.lean#L37-L55) finds a nonzero scalar row $d$ unique in $U$ at its squared radius. The proof constructs it from the peak. An action preserving the radius and carrying $U$ into itself must fix $d$ up to agreement. Its inverse scalar gives the unit on the same line. Fixing the unit fixes every reached row because they lie on that line. In this sense all stages have the same stabilizer. Extension of a symmetry defined only on a restricted stage to the full table remains open.

## Check the proofs

From `concise-ch2-cp2-rh/arrow-of-time`, the following commands use Python 3.11 or later. They do not start Lean.

```sh
python3 -B check.py --review
python3 -B check.py --show Aligned ScalarFact SingleFact PredictsCell
python3 -B check.py --show TableAction.mk KeepsLabels KernelEdges
python3 -B check.py --show PairedAfter ReachedRows ContactLevel PathCompact PathPartner
python3 -B check.py --why thermal_feedback_from_datum thermal_pair_blank
python3 -B check.py --why thermal_rebuild_from_datum rball_avoid
python3 -B check.py --why thermal_sight_from_datum sight_collision
python3 -B check.py --why thermal_sight_from_datum thermal_pair_shift_full
python3 -B check.py --why thermal_sight_from_datum thermal_stage_threshold
python3 -B check.py --why thermal_sight_from_datum thermal_stage_anchor
python3 -B check.py --why thermal_three_from_datum thermal_second_no_blank
python3 -B check.py --why thermal_three_from_datum thermal_pair_blank
python3 -B test_check.py
```

`--review` runs the [saved checks](check.py) and prints dependency counts. `--saved` runs the same checks with a short verdict. They check the local source manifest, shared replay inputs, [291 local declarations](audit/local.json.gz) and [shared record](../abc-internal/support/ledger.json.gz) against pinned hashes. They compare all five printed inputs with selection, check ten full statement hashes and inspect declaration kinds and dependencies. These checks trust the saved records and checker. They cannot establish proof validity by themselves.

`--show` prints shortened names and flags abbreviated bodies in the shared record. The local types and definition bodies are fully printed. `--why` follows a shortest path through types and proof terms. A reference in a type can suffice for such a path.

### Run Lean

```sh
python3 -B check.py --replay
```

Running `check.py` with no flag also starts replay. The checker uses the [shared runner](../abc-internal/audit/runner.py) and its pinned macOS arm64 Lean 4.29.1 executable. The default path is `~/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean`. Set `MODULAR_LEAN` to its absolute path if installed elsewhere. Compare `shasum -a 256` on the executable with `b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997`. Matching the version string alone is insufficient. The hash covers the executable only. Its dynamically linked libraries remain part of the trusted installation. On other platforms use the saved check for inspection.

The [guard](../abc-internal/audit/lean_guard.py) requires a readable process list. It waits for the shared lock and stops on conflicting unguarded Lean or Lake processes. The checker uses one worker, sets a 7,500 MiB allocation limit and monitors resident memory against the same threshold. The temporary build uses the existing [foundation](../abc-internal/support/terms.gz) and [loader](../abc-internal/audit/Load.lean). It needs no network or Lake project. The dependency check excludes the shared package’s abc theorems from all ten results.

[Replay](audit/Replay.lean) compares the actual binder domains with `polar_select`, checks that all local declarations are used and replays 3,578 general declarations from an empty environment at zero trust. A second replay checks 6,817 declarations including all five closed examples. Only the examples use native naturals and the earlier field model. The checker also substitutes an invalid proof for each general theorem and checks rejection. It regenerates the **local** record of statements, definition bodies and dependencies. It checks the inherited terms during replay. The older display record is separately pinned by hash. The verifier depends on Lean's kernel and type theory.

### Source history

The checker verifies this checkout against the pinned records. It does not fetch historical commits or verify their ancestry.

The four Arrow modules collect the required earlier geometry and thermodynamics declarations. Sources include the [return arithmetic](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/tree/44fe2df4b87d875f2f9dc33755502a9ff7396f6b/concise-ch2-cp2/verification/work-intrinsic-return-row-order) and [thermodynamics at 64f7a1f61](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/tree/64f7a1f6195fc3f0bc9d03019079cecaf38140c9/concise-ch2-cp2-rh/thermodynamics). The shared foundation was already present at `f9042a371`. The original order and reconstruction statements and their witnesses match [Arrow of time at 44fe2df4b](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/44fe2df4b87d875f2f9dc33755502a9ff7396f6b).

The five Sight modules collect the proof of [exceptional observations at 9fc26aff1](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/tree/9fc26aff13747367af5d1d6f61a0997269ef4541/concise-ch2-cp2-rh/observability) with its eight missing prerequisites from the same revision. The checker pins the original printed types of the general theorem and its model. [sight_at_origin](SightReturn.lean#L65) exposes the proof at the origin used by the iteration. [thermal_pair_shift_full](ArrowPaired.lean#L116) exposes the half-root equality already established inside the original proof. Its [earlier interface](ArrowPaired.lean#L180) remains available.
