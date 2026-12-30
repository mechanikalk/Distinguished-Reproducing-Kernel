# Radial response on the measured compact sections

The [public proof](ParticleResponseReturn.lean) starts with the same one positive entry and two return equalities as [polar_select](../../polarization/RHPolarSelection.lean#L46). For every admissible unit it recovers the kernel pair, the scalar operations and the comparisons below. The [closed example](ParticleResponseModel.lean) exhibits all four response profiles in one solution. The [previous package](../README.md) gives the distinct scaling orders of compact sections.

The question suggested by *Particles as Compact Dual Modes*, sections on the calculated radial decomposition and the three positive channels, is whether the response profiles can be distinguished on actual measurements. No external polynomial basis, matrix, list of eigenvalues or particle assignment is an input.

## Independent readings

1. At a point of squared radius $a$ read the column along the ray through that same point. [DegreeRow](ParticleDegreeRow.lean) compares its coefficients to the actual compact diagonal. Multiplication by the diagonal recovers the unnormalized coefficients. The comparison does not name their values.
2. Write $q$ for quadrance and $s$ for spread. [The calculation](ParticleContraction.lean) gives the normalized readings $(s^3,3qs^2,3q^2s,q^3)$ with $s+q=1$. The [critical-line test](ParticleCalibration.lean) on the same observation identifies reversal with the graph condition on the kernel pair.
3. A [linear combination](ParticleBlend.lean) of these readings, with coefficients $(I,J,N,W)$, equals the reciprocal diagonal times the cubic with coefficients $(I,3J,3N,W)$ in $a$. [Factor out the common scale](ParticleWeights.lean) and [compare four attained radii](ParticleRoots.lean). Agreement at just one point on each of the four order shells forces the four input rows to agree separately. The [proof of independence](ParticleIndependent.lean) derives the shells and the nonvanishing of the scale. It does not choose a preferred point on any shell.
4. The four [measured moments](ParticleMoments.lean) give $1,q,q^2,q^3$. The [coordinate conversion](ParticleCoordinates.lean) and its [evaluation proof](ParticleBasis.lean) work in both directions. For example, the cubic $a_0+a_1q+a_2q^2+a_3q^3$ uses the four weights

$$
(a_0,\ a_0+a_1/3,\ a_0+(2a_1+a_2)/3,\ a_0+a_1+a_2+a_3).
$$

The factor $1/3$ is obtained by inverting the recovered third count. The [identification theorem](ParticleIdentify.lean) compares the scalar polynomials by actual observations. These are four independent **radial readings**. This does not give the ranks of the underlying spaces of sections.

## What fixes the weight?

On the measured radial vector, the [inverse metric and coordinate factors](ParticleMetric.lean) yield $S=qs$. Their density-weighted contraction is $qS$, one third of the quadratic reading. [ContractionLaw](ParticleWeight.lean) asks which cubic in the measured coordinate has that value everywhere. The four attained shells force the coefficients $(0,0,1,-1)$. Thus the weight is $q^2-q^3$. No division by $q$ is used, so the observation at the origin is retained.

## What is constructed and what is forced?

[FluxAction](ParticleAction.lean) forms the formal divergence of this weight acting on the derivative of a scalar profile. This is the same mathematical construction studied in the [earlier radial calculation](../../ZONAL.md). For a weight $Uq^2+Vq^3$ and a cubic profile $F$, write $Y$ for its output. In ordinary polynomial notation its defining calculation is

$$
qY=-\frac{d}{dq}\left((Uq^2+Vq^3)\frac{dF}{dq}\right),\qquad
Y_j=-(j+2)\left(U(j+1)a_{j+1}+Vj a_j\right).
$$

The coefficient after the cubic is zero. Lean works with successive recovered counts and formal products. It proves existence and row uniqueness of this output for every scalar profile. The measured weight fixes $U=1,V=-1$. Choosing to study this divergence remains a mathematical construction. Neither its physical role nor uniqueness among possible actions follows from the weight alone.

[RadialMode](ParticleProbe.lean) asks for a nonblank measured input with the same output multiplier at one observation on each order shell. It contains no label formula. The [coefficient comparison](ParticleEigen.lean) gives proportionality at every input and the adjacent flux equations. A blank initial coefficient forces the next three to be blank, so [normalization at the origin](ParticleOrigin.lean) is legitimate.

Starting at the unit, [adjacent flux determines the coefficient path](ParticleTransport.lean). The [fourth coefficient vanishes](ParticleTruncate.lean) exactly when the trial value labels an observed order. The [comparison](ParticleComparison.lean) gives both existence and exhaustiveness for the action, including all unnormalized inputs. The [ordered labels](ParticleLabels.lean) come from $j(j+2)$, or equivalently the paired projection count minus the unit.

The last column writes the normalized profiles explicitly in ordinary rational notation. These expressions come from substituting each label into the proved recurrence. The [exact arithmetic tests](test_response.py) check the table and the change of basis. Lean states the result through recovered sums, products and row agreement.

| Order $j$ | Paired count $(j+1)^2$ | Response multiplier | Normalized profile in $q$ |
| ---: | ---: | ---: | --- |
| 0 | 1 | 0 | $1$ |
| 1 | 4 | 3 | $1-\frac32 q$ |
| 2 | 9 | 8 | $1-4q+\frac{10}{3}q^2$ |
| 3 | 16 | 15 | $1-\frac{15}{2}q+15q^2-\frac{35}{4}q^3$ |

All equalities and uniqueness statements here compare rows. The first coefficient following the normalized unit already separates the four profiles. The constant profile combines all four readings with equal weights. A scaling order and the corresponding response profile are different objects.

## Remaining questions

* Does another exact comparison on the same observations select this action, including its derivative rule and normalization? A rescaling of the action preserves the profile directions and changes their nonzero multipliers.
* Which dimensions and invariant pairings of the full section spaces follow from the measured geometry? The number of projection reports does not settle either question.
* Which transformations preserve a complete mode, including the two kernel faces? No identification of these profiles with particle species, masses, charges, spin or generations has been proved.

## Verification

All 58 theorems and 10 definitions in this extension have empty axiom lists. The [saved replay](../../verification/particle-response/replay.txt) rebuilt these 24 modules against 198 prepared local dependencies whose sources matched the previous build after its direct-cycle patch. The checker compared the entire earlier particle inventory, including the binder records. It checked all three public inputs against the locked selection in the kernel and rejected a corrupted proof.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| General proof closures without host natural numbers or the field example | 3,558 | 2,952 |
| Combined replay with closed examples | 6,815 | 5,398 |

The field construction used by the closed examples still depends on host natural numbers. The general proof inherits the logical declarations of the original datum. The [checker](check_response.py) verifies that no additional host declarations enter the general proof. The replay used the single-process guard with a 9,536 MiB limit. Three resident memory samples were unavailable during process exits. The highest available sample was 998,000 KiB.

Run these commands from the compact-dual copy.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B particles/check_particles.py
python3 -B particles/test_particles.py
python3 -B particles/response/check_response.py
python3 -B particles/response/test_response.py
```

For a fresh proof replay use `python3 -B particles/response/check_response.py --replay`. With the matching particle and thermal stages present, `--prepared` reuses the staged dependencies and still replays the complete closures in empty kernels. Both options require the base proof data and compiler described in the [parent package](../README.md#verification-of-the-scaling-and-shell-results).
