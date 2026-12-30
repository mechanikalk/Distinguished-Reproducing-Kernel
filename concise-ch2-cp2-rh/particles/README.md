# Particle derivation from the return datum

This package asks which modes, distinctions and symmetries the [return datum](../polarization/RHPolarSelection.lean#L46) forces. It builds on the [critical-line comparison](../incidence-line/README.md) and the [measured thermal shells](../thermodynamics/PROJECTION-COUNTS.md). It follows the [contributor guide](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md). The public inputs are the type, the relation, one positive entry and the two local return equalities. All scalar equalities compare rows.

The [main theorem](ParticleModeReturn.lean#L29) proves exactly four scaling orders in the compact section span. It connects reversal of their diagonal readings to the internal critical line and compares radial coefficient support with thermodynamic projection measurements. [The closed example](ParticleModeModel.lean#L24) exhibits these conclusions together. The [radial response extension](response/README.md) proves independence of the four readings on measured shells and classifies the profiles of the formal divergence. Identifying physical particles remains open.

The October 2026 revision of *Particles as Compact Dual Modes*, especially sections “The calculated radial decomposition” and “What the radial spectrum proves about three channels”, suggests the first question. The earlier calculation uses a degree decomposition and a radial response operator. Can the observations already made on the two kernel faces detect those same distinctions? None of the earlier paper's particle states, programs or physical assignments is imported.

## Can projection reports detect a terminal radial coefficient?

At a recovered count $j$, [count single projection readings and ordered pairs](../thermodynamics/ThermalProjectionCensus.lean#L22). Let $k,c$ be the two measured range endpoints. The shell comparison gives $k=j+1$ and $c=k^2$. On a shell of squared radius $j$, these are also the first diagonal and its square. The compact kernel diagonal is $kc$.

Independently take the existing [local radial flux equation](../RHZonalFlux.lean#L24) with coefficient $a$ at $j$, next coefficient $b$ at $k$, and trial value $z$. Its [coefficient identity](../RHZonalStep.lean#L23) is

$$
(j+1)(j+2)b=(j(j+2)-z)a.
$$

If $a$ is nonblank, the next coefficient vanishes precisely when $z+1=c$. Conversely this measured count gives a terminal equation for **every** nonblank incoming coefficient. For $a=0$ the test loses its ability to distinguish $z$. The calculation can use the two cancellation laws on rows without assuming that equal rows have identical names.

The [critical comparison](../RHCasimir.lean#L19) uses a scalar and its adjoint. The spread $t$ on this very shell is self-adjoint. The measured quadrance $q$ satisfies $q+t=1$, $kt=1$ and $kq=j$. Hence $t+t^*=1$ exactly when $j=1$. This picks out the unit shell using the same unit and involution.

| Squared radius $j$ | Single reports $k$ | Ordered reports $c$ | Terminal value $z$ |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 |
| 1 | 2 | 4 | 3 |
| 2 | 3 | 9 | 8 |
| 3 | 4 | 16 | 15 |
| 4 | 5 | 25 | 24 |

The extra row is important. The numerical agreement at $0,3,8,15$ continues at $24$ and beyond. Counting and the terminal equation alone cannot justify truncation at degree three. An individual coefficient equation does not supply a whole eigenvector. Ordered reports can produce the same output, so the count alone gives no dimension theorem for a space of sections.

## Which scaling orders actually occur?

Start with the [span of all compact columns](../RHSectionSpan.lean#L26). This is the least family containing those columns and closed under addition, scalar multiplication and equivalent readings. The span and the following tests are observables. The datum supplies the columns and the scalar operations. No assertion about what qualifies as a physical particle enters the construction.

The [single multiplier test](ParticleCutoff.lean#L39) asks whether a section has the same output multiplier at every input when the input is doubled. Take any section $F$ in that span with at least one nonblank value. The [gain theorem](ParticleGain.lean#L73) gives

$
(\forall x,\ F(2x)=\lambda F(x))
\quad\Longleftrightarrow\quad
\exists j,\ \lambda=2^j\quad\text{and}\quad
\forall s,x,\ F(sx)=s^j F(x).
$

Here $s$ ranges over the recovered scalars and $j$ is a recovered count. The order is unique up to row agreement. The left side uses no exponent. The [classification](ParticleSpectrum.lean#L56) shows that such a nonblank section of order $j$ exists exactly for $j=0,1,2,3$. In particular order four is excluded. General sections can mix orders and need not satisfy the single multiplier test.

1. [Expand an actual column](ParticleExpand.lean) along $sx$. Closure under the operations defining the span gives [a cubic expression for every section](ParticleSpan.lean#L50), $F(sx)=a+sb+s^2c+s^3d$. The degree bound comes from the selected kernel.
2. [Compare the four readings](ParticleSample.lean#L51) at $1,-1,i,-i$. Opposite pairs recover the two even and two odd terms. Either quarter turn works. The readings determine each coefficient uniquely. The four samples alone would conflate the constant function and $s^4$.
3. [Pull the scalar actions through the kernel](ParticlePull.lean) and [split the opposite readings](ParticleSplit.lean). The [four components](ParticleComponents.lean#L27) are sections of the original span, have their respective powers, and sum to $F$ at every input. The [unit column](ParticleSpectrum.lean#L26) realizes all four, with readings $(1,3,3,1)$ at the unit.
4. [Compare doubling before and after evaluation](ParticleCutoff.lean#L67). On the coefficients at each input the multipliers are $1,2,4,8$. A nonblank coefficient fixes the common multiplier. Faithfulness of powers of two transfers that agreement to every scalar on the same section. This argument also handles coefficients that vanish at some inputs.

## Where do the critical line and the thermal measurements meet?

For a diagonal column at a point of squared radius $a$, the measured spread $s$ and quadrance $q$ satisfy $(1+a)s=1$, $(1+a)q=a$ and $q+s=1$. The [diagonal calculation](ParticleSymbols.lean) identifies both metric determinants with the reciprocal compact diagonal $m=s^3$. At squared radius $q$ on the partner face the kernel has the same diagonal value as on the compact face at $a$. Multiplying the four compact readings by $m$ gives

$
(s^3,\ 3qs^2,\ 3sq^2,\ q^3).
$

Their sum is one. The [reversal theorem](ParticleReversal.lean#L27) proves the equivalence of four tests on this same observation.

* Reversing the four readings leaves them unchanged.
* The spread satisfies $s+s^*=1$.
* The squared radius is one.
* For the difference $d$ satisfying $q+d=s$, an indexed relation for the same kernel pair has a nonblank member pairing to zero against all its members in the [critical-line comparison](../incidence-line/RHGraphLine.lean#L66).

At the origin the two middle entries coincide because both vanish. Agreement at the endpoints excludes that case and permits cancellation. At the unit shell the four entries are $(1,3,3,1)/8$. The graph equivalence uses both directions of the existing internal proof. It does not identify zeros of an external function.

## What distinguishes the radial labels?

The [coefficient sequence](../RHZonalSequence.lean) begins with the unit. At each recovered count it follows the flux equation above. The [row comparison](ParticlePath.lean) proves existence at a representative of every index row and uniqueness of the coefficient row. No assumption that equal rows have identical names is needed.

For the label $\ell=n(n+2)$, the [support theorem](ParticleSupport.lean#L86) shows that the coefficient at count $j$ is nonblank exactly when a point of squared radius $n$ has squared projection $j$ on the unit direction. The successor step on each side excludes exactly the endpoint. The [terminal comparison](ParticleTerminal.lean#L25) now tests the final flux along a sequence starting at one. The trial label stops after a nonblank coefficient at row $n$ exactly when it agrees with $\ell$. Different count rows give different label rows.

Restricting this comparison to the four realized orders gives labels $0,3,8,15$. The next count still has a shell and a terminating sequence at $24$. It has no nonblank homogeneous compact section of order four. Thus the finite list comes from applying both tests.

## What remains open?

* The order of a homogeneous section and the terminal index of a radial sequence are different observations at the same count. These theorems do not establish that a degree component is a radial eigenvector. In the earlier paper the constant radial reading is the sum of all four normalized readings.
* Determine the dimensions of the full component spaces. Independence of four radial readings and the counts of projection reports leave those dimensions open.
* Determine whether the measured geometry forces a response acting on those readings with the stated recurrence and normalization. Solving an existing coefficient equation leaves that question open.
* Derive which distinctions survive the full symmetries before comparing with particle identities or properties. No spin, charge, mass, generation count or experimental assignment follows here.

## Verification of the scaling and shell results

See the [separate response audit](response/README.md#verification) for the next 24 modules.

Both the [shell comparison](ParticleShell.lean#L28) and the [classification](ParticleModeReturn.lean#L29) have the three binder domains of `polar_select`. Each goes through `rax_solution_iff` and `au_criterion` to obtain the operations, frame and kernel pair. The membership rule records the conclusion after the proof. The [shell](ParticleShellModel.lean#L23) and [mode](ParticleModeModel.lean#L24) examples go through `polar_closed` and `polar_recover` without external inputs.

These examples use the existing field construction, which uses host natural numbers. The general proofs use the recovered counts. Both inherit the type theory of the locked datum, including its logical connectives. No particle source imports an external library.

The [independent replay](../verification/particles/replay.txt) checked 198 source files with one guarded Lean worker at a time, capped at 9,536 MiB. The highest observed resident sample was 954,464 KiB. The monitor reported 28 unavailable samples as processes exited. No run required a guard retry. All 53 theorems and six definitions in the initial 26 modules report empty axiom lists. The kernel rejected a deliberately corrupted proof.

| Replay | Declarations | Theorems |
| --- | ---: | ---: |
| Both general proofs without `Nat` or the constructed field | 3,478 | 2,884 |
| Including both closed examples | 6,734 | 5,329 |

The checker compares shared declarations against the [internal critical line](../incidence-line/README.md) at `4fe8bb34e` and the [thermodynamics package](../thermodynamics/README.md) at [commit 64f7a1f61](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/64f7a1f6195fc3f0bc9d03019079cecaf38140c9).

From the root of this copy, run `python3 -B particles/check_particles.py` for the saved inventory and `python3 -B particles/test_particles.py` for the regression tests. The optional `--replay` flag on the checker rebuilds the required local dependencies and replays the results in empty kernels. This requires the existing prepared base proof archive and matching compiler used by the [thermodynamics checker](../thermodynamics/check_thermal.py).
