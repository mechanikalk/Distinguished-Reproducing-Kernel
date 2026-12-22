# Internal comparisons from the compact dual

[Starting proposition](proof/InternalSelection.lean#L5770) · [Two-frame result](proof/InternalSimultaneous.lean#L1963) · [Verification](#verification)

This is the part of the [particle development](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/1380eccd9cc2d5cfe8d2d6f534be83105104941a)
that can be read directly through the two recovered tables, their columns,
the motions preserving them and comparisons of those readings. It uses
the input at the [critical-line checkpoint](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69).

## What is given

Fix a type of names $X$ and a binary relation $Q$. The single hypothesis
on $Q$ consists of one positive entry and two local return equalities.

* The first equality reproduces each entry using a blank origin and two
  applications of the [active link](proof/InternalDirectionsAndRows.lean#L78).
* The second equality reproduces a directional reading uniformly over
  tables with the [same views](proof/InternalDirectionsAndRows.lean#L71).
  The witnessing table must have those views or be blank.

The [direction and agreement definitions](proof/InternalDirectionsAndRows.lean#L11)
and [read-through operation](proof/InternalDirectionsAndRows.lean#L89)
make both equalities precise. Equality of measured values is agreement
of rows. A unit exists and the results apply at each admitted unit.
The [reverse implication](proof/InternalSelection.lean#L5757) takes a
solution and its mark and recovers the input. It does not furnish an
initial instance by itself.

## What the two-frame result says

The two motions have complementary gains $a,b$ with $a+b=ab=1$.
Compare a primitive reading with the marked direction $A$. The motion
sum on $A^2$ has gain $a^2+b^2=-1$. On $AB$ it has gain $ab+ba=2$.
The [projection count](proof/InternalCompactSections.lean#L100) on a live
quadratic is three. Hence the two [measured contributions](proof/InternalProducts.lean#L95)
are $-1/3$ and $+2/3$.

A [coupling](proof/InternalProducts.lean#L2053) is a two-input reading tested
using the compact span, the origin, squaring and motions invisible on
the cubics. For a nonzero coupling $\Phi$ ask whether

$$
\Phi(Rx,Ry)+\Phi(Sx,Sy)=q\Phi(x,y)
$$

holds for all pairs. Repeat the test with $\Phi(Tx,Ty)$, where $T$ is
the area action of an exact cycle. The [tests](proof/InternalSimultaneous.lean#L26)
do not prescribe the two multipliers or require them to agree.
[Both are forced to be one](proof/InternalSimultaneous.lean#L1045).
The survivors have exactly the form

$$
\Phi(x,y)=(A(x)B(y)-B(x)A(y))Z(y)
$$

for a unique nonzero linear reading $Z$. The same characterization is
equivalent to vanishing of the entire diagonal. The proof constructs
examples and [separates the tests](proof/InternalSimultaneous.lean#L1308).
[Both components](proof/InternalSimultaneous.lean#L1490) occur, with the
two distinct fractional readings. Their sum has no single first-input
reading of that kind.

**Scope.** The comparisons define questions about the recovered tables.
The datum supplies the objects, the examples and the equivalences.
It does not require every coupling to pass the two tests. Definite
joint weight isolates two lines up to scale. Mixtures also exist.
The additive reading is determined after its primitive measurements
are specified, and differs from the motion sum on a product. No physical
identification of the fractions or the states is asserted.

## Which proofs were retained

Each entry below has exactly the three input domains of `polar_select`
and uses that theorem. Helper results can be conditional. Their use
is traced through the full proof, including proof terms, declarations
in types and every retained public statement. The [internal line](proof/InternalMeasurements.lean#L3367)
and thermal projection results appear where needed. No identification
with external zeros, dynamics, energy levels or particle lists is used.

| Entry point | Comparison |
|---|---|
| [`particle_factor_return`](proof/InternalCriticalMotions.lean#L1749) | Compare a motion and its displacement on the same compact sections. |
| [`particle_trace_return`](proof/InternalCriticalMotions.lean#L3491) | Resolve the gains of the sum of the forward and inverse readings. |
| [`particle_joint_return`](proof/InternalCriticalMotions.lean#L5647) | Compare gain and scaling order on the same live section. |
| [`particle_composition_return`](proof/InternalProducts.lean#L986) | Determine the additive reading once the two primitive measurements agree. |
| [`particle_center_return`](proof/InternalProducts.lean#L1823) | Find motions invisible to every cubic section. |
| [`particle_coupling_return`](proof/InternalProducts.lean#L3789) | Recover both input orders and the two quadratic rows of a coupling. |
| [`particle_alternating_return`](proof/InternalProducts.lean#L5160) | Identify exactly the couplings whose diagonal vanishes. |
| [`particle_cyclic_return`](proof/InternalQuadraticMetric.lean#L1467) | Distinguish the three quadratic responses transported by the same cycle. |
| [`particle_metric_return`](proof/InternalQuadraticMetric.lean#L3448) | Recover the pairing from the quadratic columns of the compact kernel. |
| [`particle_tripod_return`](proof/InternalQuadraticMetric.lean#L5329) | Test cyclic transport and perpendicularity on the same three readings. |
| [`particle_area_return`](proof/InternalArea.lean#L1048) | Construct the area actions and test their cancellation. |
| [`particle_closure_return`](proof/InternalArea.lean#L2369) | Compare composition of two area actions with the next quadratic reading. |
| [`particle_turns_return`](proof/InternalArea.lean#L3973) | Read the two directions on the same exact cycle. |
| [`particle_rephase_return`](proof/InternalArea.lean#L5720) | Determine which changes of phase leave the comparisons unchanged. |
| [`particle_mean_return`](proof/InternalExactCycles.lean#L1823) | Use the ordered product and the kernel together to fix the mean. |
| [`particle_shared_return`](proof/InternalExactCycles.lean#L3273) | Test one motion on both inputs of all six readings. |
| [`particle_mixing_return`](proof/InternalExactCycles.lean#L4943) | Determine which changes of the two directions preserve the exact tables. |
| [`particle_rotation_return`](proof/InternalExactCycles.lean#L6362) | Separate preservation of the ordered product from preservation of the cycle. |
| [`particle_covariance_return`](proof/InternalExactCycles.lean#L7564) | Recover the complementary motion and compare the transported reference. |
| [`particle_probe_return`](proof/InternalComponents.lean#L1659) | Classify the two fractional responses and recover tables from paired readings. |
| [`particle_together_return`](proof/InternalSimultaneous.lean#L1963) | Classify simultaneous return with independent multipliers in the two frames. |

The other 18 particle entry points reach a prescribed radial label or
flux comparison. They remain in the research branch, along with the
exchange operators, auxiliary physical interpretations and independent
examples. A few lemmas originally written in those files are required
by the retained results. Only those declarations were carried over.

## Verification

Run these commands here. The default checks use the saved inventory.
The last command performs a fresh build and submits the declarations
to an empty Lean kernel at trust level zero.

```sh
python3 -B check.py
python3 -B test_check.py
python3 -B check.py --replay
```

The rebuild uses the pinned Lean 4.29.1 executable from the parent
development. Set `MODULAR_LEAN` to its path if needed. It requires
the matching compiler distribution and a readable process list.
The [shared guard](tools/lean_guard.py) limits Lean to one process
and 9,536 MiB for both allocation and resident memory. There is no
Lake project, package download or dependency on an existing build tree.

* The 17 mathematical chapters use local imports only. Their first
  supplier, `DatumSupport`, is materialized in the temporary build by the
  [support loader](tools/DatumSupport.lean.in). It rechecks [1,129 earlier declarations](verification/support.txt)
  from a reduced [proof archive](verification/support.gz). That archive
  contains proof terms, with no module imports or environment extensions.
  Preserve it with the source. Its hash is pinned in [the checker](check.py).
* The loader and [replay driver](tools/Audit.lean.in) use the existing
  Lean metaprogramming and printing facilities solely for verification.
  Normal elaboration still uses Lean's implicit prelude. The empty-kernel
  replay includes every reachable term, rejects axioms, quotients,
  unsafe and partial constants and checks that a deliberately damaged
  proof fails. No new host declaration beyond the selection baseline
  is permitted. The inherited logical rules and the Lean kernel remain
  part of the foundation. The verifier uses the same five Lean modules
  as the earlier modular checker.
* The [inventory](verification/kernel.json.gz) and [summary](verification/summary.json)
  record the checked declarations, statements and source hashes.
  [Negative tests](test_check.py) cover extra inputs, changed conclusions,
  missing suppliers, unrelated constructions, library imports and
  additions to the host logic.
* The earlier [closed witness](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/1380eccd9cc2d5cfe8d2d6f534be83105104941a/concise-ch2-cp2-rh/particles/together/ParticleTogetherModel.lean#L30)
  and [replay record](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/1380eccd9cc2d5cfe8d2d6f534be83105104941a/concise-ch2-cp2-rh/verification/particle-together/replay.txt)
  establish nonvacuity separately. They use a natural-number field
  construction and are excluded from this package. A fresh check here
  certifies the implications from the datum only.

### What changed when grouping the source

The compact package has 3,081 explicit mathematical declarations.
The 21 public results and the selection theorem have exactly the same
three input domains. All 22 report empty axiom lists. The replay checks these domains structurally and
rejects a fourth argument. Each theorem is proved before the checker
tests its recording in the solution.

| Reachable declarations | Research modules | Grouped chapters |
|---|---:|---:|
| Selection alone | 3,266 | 3,133 |
| Added for the 21 results | 1,149 | 1,149 |
| Total | 4,415 | 4,282 |
| Theorems within the total | 3,758 | 3,758 |

Lean shares pattern-matching definitions within a module. Grouping the
source reduced the number of generated `match_N` definitions from 203
to 70. A direct comparison of the two selection inventories therefore
reports a difference. The checker pins both raw inventories separately.
For comparison across layouts it expands only references to generated
matchers, keeping the named declarations, types and other dependencies
intact. The extension rows match directly, including their dependencies.
This comparison checks statements and dependency lists. The fresh replay
checks proof terms for correctness.

The optional command `python3 -B check.py --compare` checks the historical
records directly from local Git objects. It also compares the selection,
common statement types and theorem binders with the [reciprocal and
adjoint proofs](../verification/datum-return/README.md) at `ce7b695e7`.
The command needs all three revisions locally and never fetches them.
See the [fresh replay record](verification/replay.txt). The original datum
lock was checked on the research branch before extraction. No change to that
lock or to the source branch is needed.

When extending this package, state the comparison in terms of existing
readings first. Derive its witnesses, test competing explanations and
retain conditional clauses in the interpretation. Keep speculative
constructions separate. The [contributor guide](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/1380eccd9cc2d5cfe8d2d6f534be83105104941a/concise-ch2-cp2-rh/DATUM-DRIVEN-LEAN-DEVELOPMENT.md)
describes the discipline and the remaining work on eliminating host rules.
