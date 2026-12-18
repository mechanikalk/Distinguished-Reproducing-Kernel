# What the return proof establishes

The December 16 proof still holds. It recovers the specified formal datum. The open question is what forces the evaluation procedure itself.

## Where the distinction arose

| Checkpoint | Input and result |
|---|---|
| December 16, unique closure, `b67a28a69` | The [two-way proof](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/b67a28a699def7b90fc5af28f4a0b5c19d781e89/concise-ch2-cp2/verification/work-intrinsic-return-row-search/fold/FoldAdmission.lean#L106) equates the formal datum with a table fixed by the prescribed reconstruction, a trial on that table, and identification of the given contacts with one of its faces. The [guide](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/b67a28a699def7b90fc5af28f4a0b5c19d781e89/concise-ch2-cp2/verification/work-intrinsic-return-row-search/DATUM-IN-ENGLISH.md) explicitly separates preservation from recovery. |
| December 16, modular proof, `77923b8e5` | The archived definition in `Datum.lean` (lines 17–33 of the packaged base) requires a shift with an output for every input, preservation of directional agreement, and a turn. The converse in `History.lean` (lines 139–162) starts with a particular full reply and a record of the continuation rule. |
| December 17, `a8c003292` | [Recovery of a global motion](recovery/RHRecoveryTests.lean#L42) uses a local condition. Apply its agreement equivalence to a point and itself. Reflexivity already gives existence of a local step. The shared-output condition likewise supplies a perpendicular output. |
| Current separate copy | [All three motion statements](sample/RHSampleInputs.lean#L43) are conclusions. The [equivalence](sample/RHSampleCriterion.lean#L21) displays the hypotheses still used to derive them. |

The copies of `Datum.lean` and `History.lean` in the base archive match the December 16 modular commit byte for byte.

For instance, $K=\operatorname{rebuild}(K)$ has two parts to its meaning. The equality says every entry agrees. The definition of $\operatorname{rebuild}$ specifies how a new entry is computed. The earlier proof used that definition. The [growth example](recovery/RHRecoveryBoundary.lean#L24) preserves all entries under paired changes and still fails to admit a frame. If evaluation is left unspecified, even the identity map fixes every table. The [four-coordinate example](RHCancelBoundary.lean#L38) satisfies the boxed recognition law, its iteration, symmetry, a blank, a self-contact and a four-cycle while failing solution existence at every mark. This tests that precise conjunction. It does not test every possible interpretation of self-evaluation.

## What the local comparison now needs

Take a self-contacting mark $e$ and one live point missing itself. A live row contains a positive entry. Two rows are disjoint when they have no positive column in common. The definitions of [direction and agreement](Directions.lean) come from (4) and (5).

The earlier [returned representative](exact/RHExactCell.lean#L31) bundled the reading with a comparison that had to repeat on every live input and preserve all columns under all probes. The new proof uses three explicit tests in its place.

1. **Representation.** At a live reference $k$, every $x$ has a representative $v$ on $A_k$ agreeing with $x$ there. If $Q(k,x)$ holds, $Q(v,k)$ holds.
2. **A step across disjoint rows.** For each ordered pair of disjoint live rows $k,y$, some $a$ gives a [path](incidence/RHIncidencePath.lean#L17) with parameters $(a,k)$ taking $y$ to $a$. The path must [keep shared contacts](shared/RHSharedTests.lean#L13). This includes having an image for every input. Outputs of rows sharing a column must share a column retaining the old column's directions.
3. **Exchange at the unit.** Take any two paths based at $e$ that send it to their respective parameter points. If applying them in one order to $x$ ends at $e$, every outcome in the other order contacts $e$. The test quantifies over all such paths and inputs. It checks a single column, with only the positive implication.

As in the [preceding criterion](LIVE.md), every pair must agree at some live reference, and the two orders of the intersection reading must have identical outputs. The [full statement](sample/RHSampleCriterion.lean#L21) is necessary and sufficient. There are seven visible clauses where the earlier list had five. This exposes the mathematical requirements of the old third clause. It does not reduce the number of independent assumptions by counting definitions.

## Why the other comparisons follow

The reverse reading in the first test gives symmetry. Reporting a positive input then gives each live row a contact on its own direction. At the missing diagonal, that contact must be a different row, so the two rows are disjoint. The [second application](sample/RHSampleGap.lean#L34) of the same path is forced. A comparison moving its base [cannot fix any live row](sample/RHSampleMove.lean#L21). This gives a disjoint partner for every live row.

Apply the second test in both directions. We obtain

$$
  a \xrightarrow{P} k \xrightarrow{R} b \xrightarrow{R} y \xrightarrow{P} a.
$$

This composite fixes $a$. The shared readings propagate that equality to [every row](sample/RHSampleCycle.lean#L22), giving coverage even for equal rows. Two changes occur in the circuit. This argument does not establish least period four for one change.

[Exchange at the unit](sample/RHSampleUnit.lean#L22) implies exchange everywhere. For two paired changes take an input mapped to $e$ in one order. The other order contacts $e$ there. That shared positive column determines both composites on all rows. Consequently the [full column test and every returned representative](sample/RHSampleUnit.lean#L54) follow before the common reading and composition laws enter. The [reverse proof](sample/RHSampleUnit.lean#L73) recovers the three local tests.

A [separate equivalence](sample/RHSampleMiss.lean#L50) shows that the full return need only be tested on negative entries if one supplies a contact on the direction of a missing diagonal and an explicit split into reciprocated positive entries or represented negative entries. [Positive return](sample/RHSampleMiss.lean#L33) then uses a displaced reference. This alternative is independent of the forward proof.

## Scope and checks

The [marked version](sample/RHSampleCriterion.lean#L55) includes the choice of presentation and the axis naming condition. [Selection](sample/RHSampleClosure.lean#L49) identifies the ordered pair at the given unit. [Recovery on the partner](sample/RHSampleClosure.lean#L21) records the input tests. [Existence](sample/RHSampleClosure.lean#L104) constructs one instance. A theorem with hypotheses remains conditional when recorded.

The [finite checks](audit/test_sample_tables.py) compare the tests on all 512 binary relations on three named points and all 1,024 symmetric relations on four. The five-point example shows the difference between representing an answer and being able to take a step. Its rows are the blank and the pairs $(i,u)$ modulo two, with contact given by $u+v+ij=0$. Every input has a representative, yet the nonidentity change has no square root. The ten-point version modulo three has all 18 ordered disjoint steps. The [common reading test still fails](LIVE-EXAMPLES.md). These finite checks run outside the Lean replay.

The [definition inventory](verification/sample/criterion.tsv) counts seven definitions in the normalized input and eleven in the marked one. The marked presentation uses `PathMatch` in the construction of the opposite sign. There are no new user definitions. The [theorem inventory](verification/sample/inventory.tsv) records the proof arguments of the 31 new theorems and the [audit](verification/sample/totals.json) replayed 15,472 declarations, including 12,308 theorem statements, in an empty kernel environment. A deliberately corrupted proof failed its check. All 31 new theorems report empty axiom lists. The dependency check excludes the solution, frame and later converse from the forward proof of the motions. One generated match helper belongs to `sample_cover`. The [historical comparison](verification/sample/claims.tsv) remains at 172 of 198 assertions with some internal comparison, including partial ones.

From the package root run

```sh
python3 -B audit/check_sample.py --inventory
python3 -B audit/test_sample.py
python3 -B audit/test_sample_tables.py
```

Omit `--inventory` for a fresh Lean replay. The guard runs a single worker and stops if the process monitor is unavailable or resident memory reaches 9,536 MiB.
