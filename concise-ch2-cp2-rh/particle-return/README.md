# Two frames related by an exact cycle suffice to test return in every frame

[Formal input](proof/InternalSelection.lean#L5770) · [Main theorem](proof/InternalSimultaneous.lean#L1963) · [Definitions from the archive](DEFINITIONS.md) · [Verification](#verification)

A binary relation satisfying two return laws and having at least one
positive entry gives rise to two dual tables. On the compact table,
**six freely chosen scalar samples determine a coupling. Testing return
in two frames related by an exact cycle leaves exactly two free
coefficients.** Every coupling that passes both tests passes in every
frame obtained by a compact-table action. One frame alone misses some failures.

This is a conditional theorem at every admitted unit. The package proves
the implication from the [same input as the critical-line proof](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69).
A [separate construction](#existence-and-recording) supplies an instance.
The word “particle” in the theorem names refers to the [research project](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/1380eccd9cc2d5cfe8d2d6f534be83105104941a).
These results make no physical identification.

## Why the second frame matters

Write $x_1,x_2$ for the two coordinates recovered from the tables.
Consider [two couplings constructed in the proof](proof/InternalSimultaneous.lean#L1308).

$$
P(x,y)=x_1y_1y_2,\qquad N(x,y)=x_2y_1^2.
$$

Both give $z_1^2z_2$ when $x=y=z$. This vanishes on each coordinate
axis, so both pass the first test with gain one. Yet at $z=(1,1)$
the value is one. Neither can pass both tests, even if each test may
use its own gain. Subtracting gives

$$
(P-N)(x,y)=(x_1y_2-x_2y_1)y_1.
$$

The difference vanishes everywhere on the diagonal and still takes
the value $-1$ at $x=(0,1), y=(1,0)$. It passes in every allowed frame.

## What is given

Read the [first six lines of the theorem](proof/InternalSimultaneous.lean#L1963).
The parameters are a type of names $X$ and a yes-or-no relation $Q$.
The hypothesis `given` has three clauses.

1. Some entry $Q(x,y)$ holds.
2. For every $x,k,t$, the entry $Q(k,t)$ is recovered by passing
   from $(x,k)$ to $(d,o)$ and then to $(x,z)$ by two
   [active links](proof/InternalDirectionsAndRows.lean#L78), with a
   [blank row](DEFINITIONS.md#origin) at $o$, and testing $Q(t,z)$.
   An active link requires agreement for **every** binary predicate
   respecting the specified joint projections.
3. At each $e$ with $Q(e,e)$ and each $x$ in its
   [direction](proof/InternalDirectionsAndRows.lean#L15), there must exist
   a table $T$ that is blank or has the [same views](proof/InternalDirectionsAndRows.lean#L71)
   as $Q$. That same $T$ must reproduce $S(x,a)$ by
   [reading through](proof/InternalDirectionsAndRows.lean#L89) the tables
   for **every** $S$ with those views and every $a$ in that direction.

The second clause already gives [symmetry](proof/InternalSelection.lean#L792).
Together the clauses [decide which rows are inhabited](proof/InternalSelection.lean#L5669).
[Polarization](proof/InternalSelection.lean#L5524) recovers the value of a
pair on the unit direction, [unique up to agreement of rows](proof/InternalSelection.lean#L5592).
[Selection](proof/InternalSelection.lean#L5776) proves that a unit exists
and gives explicit graphs for addition, multiplication and both dual
tables at each unit. In this explanation equality of values means
[the rows agree](DEFINITIONS.md#samerow). A graph such as
`Φ x y z` says that $z$ represents the value $\Phi(x,y)$.

## What the two-frame result says

The [coupling test](proof/InternalProducts.lean#L2053) uses the span of
the compact columns in each input. The first slice must vanish at the
origin and its square must stay in the span. Moving both inputs by a
table action invisible on every cubic must preserve the value.
[These tests are equivalent](proof/InternalProducts.lean#L3853) to
being linear in $x$ and a homogeneous quadratic in $y$.
The [six samples](proof/InternalProducts.lean#L3867) are the values on
$\{e,f\}\times\{e,f,e+f\}$ for the recovered frame $e,f$.

The [two complementary motions](proof/InternalSimultaneous.lean#L1998)
$R,S$ have coordinate gains $(a,b)$ and $(b,a)$ with [$a+b=ab=1$](proof/InternalMeasurements.lean#L811).
For a **nonzero** coupling, ask whether two scalars $q,s$ satisfy
the [following tests](proof/InternalSimultaneous.lean#L26) for every $x,y$.

$$
\begin{aligned}
\Phi(Rx,Ry)+\Phi(Sx,Sy)&=q\Phi(x,y),\\
\Psi(Rx,Ry)+\Psi(Sx,Sy)&=s\Psi(x,y),\qquad \Psi(x,y)=\Phi(Tx,Ty).
\end{aligned}
$$

Here $T$ is the first area action of any [exact cycle](proof/InternalSimultaneous.lean#L2015).
The proof supplies such a cycle. Its three quadratic readings rotate under
$R$, the first area action preserves the compact table, and the ordered
product of the first two actions gives the third. For the first quadratic
$H$, the [area action](proof/InternalArea.lean#L26) is characterized by

$$
\det(Tx,y)=H(x+y)-H(x)-H(y).
$$

This is where the [area determinant](DEFINITIONS.md#wa) enters the
choice of frame. No factorization of $\Phi$ is required to construct $T$.

* The [cycle relations](proof/InternalSimultaneous.lean#L899) force
  [both gains to be one](proof/InternalSimultaneous.lean#L1043).
  The zero coupling would allow arbitrary gains.
* With gain one, [one frame tests just two diagonal values](proof/InternalSimultaneous.lean#L361).
  The remaining cubic diagonal has the form $z_1z_2 L(z)$ with $L$ linear.
  The second frame gives [two independent zeros of $L$](proof/InternalSimultaneous.lean#L99)
  because both coordinates are nonzero on each of its axes.
* Thus [the two tests together](proof/InternalSimultaneous.lean#L2036)
  are equivalent to $q=s=1$ and $\Phi(z,z)=0$ for every $z$.
  This gives return with gain one under **every** compact-table change
  of frame. The [exact family](proof/InternalSimultaneous.lean#L2059) is

$$
\Phi(x,y)=(x_1y_2-x_2y_1)(c\,y_1+d\,y_2).
$$

The two coefficients are unique up to row agreement. For a nonzero
coupling at least one is nonzero. The proof shows that the same area
form used to move the frame divides every surviving coupling.

If both gains are set to one in advance, a [weaker condition](proof/InternalSimultaneous.lean#L2032)
on the second frame suffices. Any compact-table action taking both axes
off the original axes works. The exact cycle is used to **derive** the
two gains when each is left free.

## What the fractions measure

The first-input probe multiplies a slice by the first coordinate.
In the example this tests $x_1^2$ for $P$ and $x_1x_2$ for $N$.
Their two-image gains are $a^2+b^2=-1$ and $ab+ba=2$.
The [census](proof/InternalCompactSections.lean#L279) counts squared
projections that are [internal counts](DEFINITIONS.md#rc_count).
At quadratic order these are $0,1,2$, giving three single reports and
nine ordered pairs. [CensusGain](proof/InternalProducts.lean#L86) asks
for the gain per **single** report. Solving $3q=-1$ and $3q=2$ gives
$-1/3$ and $+2/3$ for that probe. These are first-input readings. The gain of
one comes from moving both inputs together.

[Both components](proof/InternalSimultaneous.lean#L1488) occur in each
nonzero survivor. Their sum has no single first-input reading of that
kind. Requiring definite joint weight isolates two lines up to scale.
Mixtures also exist. The comparisons specify what we ask of the tables.
There is no premise that every coupling passes them.

## Existence and recording

[Recovery](proof/InternalSelection.lean#L5757) goes back from a solution
and a mark to the input. To see where an actual instance enters, follow
[the earlier existence proof](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/1380eccd9cc2d5cfe8d2d6f534be83105104941a/concise-ch2-cp2-rh/polarization/RHPolarSelection.lean#L111)
and [the application to this theorem](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/1380eccd9cc2d5cfe8d2d6f534be83105104941a/concise-ch2-cp2-rh/particles/together/ParticleTogetherModel.lean#L154).
The existence construction uses a field built with Lean natural numbers
and stays outside this package's replay.

The [recording rule](proof/InternalFoundation.lean#L6540) can store any
proved proposition in a solution. At the [end of the theorem](proof/InternalSimultaneous.lean#L2094),
Lean requires a proof of the whole conclusion before it can be recorded.
Recording supplies no premise for the classification.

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
* The [separate witness replay](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/1380eccd9cc2d5cfe8d2d6f534be83105104941a/concise-ch2-cp2-rh/verification/particle-together/replay.txt#L70)
  reports the axiom check for the historical example. The local replay
  checks only the implications from the datum.
* The [definition appendix](DEFINITIONS.md#checking-the-appendix) includes
  a separate check of its printed terms against the archive.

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
