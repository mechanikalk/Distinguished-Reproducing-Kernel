# Can shell readings identify the action on the compact sections?

The [grading result](../grading/README.md) finds a unique changing action by testing how a shared operator acts on products of sections and on exchange profiles. This package asks whether the action can be identified independently from actual column readings and the projection counts in [thermodynamics](../../thermodynamics/README.md).

The [public theorem](ParticleContrastReturn.lean) starts at the same three inputs as [polar_select](../../polarization/RHPolarSelection.lean). It constructs a witness for every admissible unit. The comparisons below are questions about the operators in the [previous classification](../operators/README.md). The quantified implications in the theorem give the scope of uniqueness. The [closed example](ParticleContrastModel.lean) realizes the entire conclusion.

## Two observations

Write $j$ for the self-pairing of a column label, $s$ for its spread and $q$ for its quadrance. In scalar notation,

$$
s=\frac{1}{1+j},\qquad q+s=1.
$$

Here $j$ labels a shell. Later the integer $n$ labels the order of a section. An operator reading on a column and a gain on a section are different measurements.

Let $z_x$ be the value of the transformed compact column at its own label $x$, divided by its original value there. Put $a_x=z_x-1$. Every shared operator has a reading at every column. This definition leaves the value at the origin unrestricted.

1. **Order of observation.** The thermal composition realizes the product of two spreads $s_xs_y$ at another column. Its quadrance is $q_x+s_xq_y$. Check whether applying that same addition rule to the observed changes gives the same answer in either order,
   $$
   a_x+s_xa_y=a_y+s_ya_x.
   $$
2. **Projection counts.** Measure the gain on a live section of each attained order. Sum the gains once per distinct projection report of that order. Check whether the sum vanishes.

[Order agreement](ParticleContrastOrder.lean) says exactly $q_ya_x=q_xa_y$. On the unit shell $q_x$ is invertible. One such reading gives a common scalar $A$ with $a_y=Aq_y$ even at the origin. Consequently order agreement is equivalent to [actual composition](ParticleContrastJoin.lean) of changes on every joined shell.

The [column moment identities](ParticleContrastDiagonal.lean) and [reconstruction from four attained shells](ParticleContrastSteps.lean) then give the whole action. Its gains on orders $0,1,2,3$ are $1,1+d,1+2d,1+3d$ where $3d=A$. This also gives an independent characterization of the product rule.

The [projection census](ParticleProjectionTrace.lean) gives counts $1,2,3,4$ for those orders. The [weighted sum](ParticleContrastTrace.lean) reduces to

$$
1+2(1+d)+3(1+2d)+4(1+3d)=10(1+2d).
$$

Zero sum gives $d=-1/2$. [Selection](ParticleContrastSelection.lean) proves both directions for the entire graph. The proof of that equivalence is audited separately from the subsequent [identification with the exchange mode](ParticleContrastMode.lean).

## What one column can tell us

For the selected action $z=s-q/2$. The [critical comparison](ParticleContrastShell.lean) identifies the measured spread $H$ on the unit shell by $H+H=1$. The normalized reading is $H^2$ exactly on that shell and vanishes exactly at $j=2$. Both shells occur.

For **any** shared operator satisfying order agreement, the following three observations are equivalent by [single-column recovery](ParticleContrastAnchor.lean).

- The sum weighted by projection counts is zero.
- At one critical column the reading equals the product of its spread with itself.
- At one column with self-pairing two the reading vanishes.

In fact two operators satisfying order agreement coincide if they have the same reading at any common column with nonzero self-pairing. The origin would tell us nothing because all such operators read one there.

The [exact arithmetic tests](test_contrast.py) illustrate why the simultaneous conditions matter. The identity respects observation order with trace ten. Gains $(1,-4,5,-2)$ give zero trace and the critical value $1/4$, yet they give $7/9$ on the second shell and fail order agreement. These examples provide no proof data.

## Particle scope

The four live families, their dimensions and the primitive variable family survive this comparison. The latter is characterized by the absence of a live product of two variable families. The new result identifies its associated operator by a separate measurement. No physical charge, mass or spin has been inferred. Neither the number of projection reports nor the number of free coefficients counts individual particles.

The [earlier manuscript](../../../papers/particles-compact-dual/tex/main.tex) motivates asking how to distinguish directions and responses. Its assignment of representation rows, numerical charge formulas and physical interpretation are outside the formal premises. What remains open is whether the same internal constraints single out particle states and determine their physical properties. Uniqueness for the stated comparisons alone does not establish that claim.

## Verification

From the separate compact-dual copy run

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B thermodynamics/check_thermal.py
python3 -B thermodynamics/test_thermal.py
python3 -B particles/sectors/check_sectors.py
python3 -B particles/sectors/test_sectors.py
python3 -B particles/operators/check_operators.py
python3 -B particles/operators/test_operators.py
python3 -B particles/grading/check_grading.py
python3 -B particles/grading/test_grading.py
python3 -B particles/contrast/check_contrast.py
python3 -B particles/contrast/test_contrast.py
```

The saved checks require the [base proof data and compiler](../README.md#verification-of-the-scaling-and-shell-results). Use `python3 -B particles/contrast/check_contrast.py --prepared` to rebuild the new modules with matching prepared dependencies and replay the proof closures. The `--replay` option also rebuilds earlier particle modules. Both use the shared single-worker guard.

The type theory and compiler are still Lean's. The general proof excludes host natural numbers and the field model. The separate closed example uses those upstream constructions. Empty axiom reports and replay are checks within this foundation.

### Recorded result

The [replay log](../../verification/particle-contrast/replay.txt) covers 12 new Lean files built against 324 matching prepared upstream modules. All 26 theorems and five definitions have empty axiom reports. The three input domains matched `polar_select`. The kernel rejected the corrupted existence proof. All six package tests passed, including the test that adds a dependency on the product rule to the selection proof. The separate datum, thermal, sector, operator and grading checks passed as well.

| Replay scope | Declarations | Theorems |
| --- | ---: | ---: |
| Public contrast result | 3,778 | 3,128 |
| Combined general proofs without Nat or the field model | 3,870 | 3,211 |
| Full archive with closed examples | 7,133 | 5,663 |

The guard ran one Lean job at a time with a 9,536 MiB limit. The highest sampled RSS was 1,020,448 KiB. Two samples returned zero. The guard stopped one attempt at compiling the closed model, which succeeded on retry. Its axiom report occurs twice in the log.

All 3,278 files at thermodynamics checkpoint `64f7a1f6` matched their original contents. The directions, views, polarization and incidence-line sources matched critical-line checkpoint `4fe8bb34`. The new modules import one another and `ParticleGradingReturn` only.
