# Particle derivation from the return datum

This package asks which modes, distinctions and symmetries the [return datum](../polarization/RHPolarSelection.lean#L46) forces. It builds on the [critical-line comparison](../incidence-line/README.md) and the [measured thermal shells](../thermodynamics/PROJECTION-COUNTS.md). It follows the [contributor guide](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md). The public inputs are the type, the relation, one positive entry and the two local return equalities. All scalar equalities compare rows.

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

## What must be derived next?

* Test the selected cubic on scalar quarter turns of one input. Determine which components can be recovered uniquely from those actual table entries and which remain unchanged when the turn is reversed.
* Compare their normalized diagonal readings to the metric determinants on the reciprocal thermal shells. Identify the component spaces and prove independence before assigning ranks.
* Derive the response on that space, including its normalization, or exhibit the remaining freedom. A formal flux test by itself gives no reason for all admissible responses to obey it.
* Test which transformations and distinctions survive on the whole mode. Keep all comparisons with observed particles separate until the internal results warrant them.

The first proof files are [the local comparison](ParticleCensus.lean), [the public statement](ParticleShell.lean) and [the unit-shell example](ParticleShellModel.lean).

## Verification

The [public theorem](ParticleShell.lean#L28) takes exactly the three binder domains of `polar_select`. The [unit-shell example](ParticleShellModel.lean#L23) is closed. On that shell the critical comparison holds, the stopping value is nonblank, and every trial value giving the terminal equation agrees with it as a row.

The [independent replay](../verification/particles/replay.txt) used one guarded Lean worker capped at 9,536 MiB. Two attempts stopped for unavailable memory samples and succeeded on a guarded retry. The highest observed resident sample was 961,424 KiB. All three new theorems have empty axiom lists.

| Replay | Declarations | Theorems |
| --- | ---: | ---: |
| General proof without `Nat` or the constructed field | 3,389 | 2,811 |
| Including the closed example | 6,646 | 5,255 |

The checker compares shared declarations with the [thermodynamics package](../thermodynamics/README.md) at [commit 64f7a1f61](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/64f7a1f6195fc3f0bc9d03019079cecaf38140c9). The original critical-line commit is `4fe8bb34e`. This first theorem uses the adjoint comparison from that development. It makes no assertion about external zeta zeros or physical particle identities.

From the root of this copy, run `python3 -B particles/check_particles.py` for the saved inventory and `python3 -B particles/test_particles.py` for the regression tests. The optional `--replay` flag on the checker rebuilds the required local dependencies and replays the results in empty kernels. This requires the existing prepared base proof archive and matching compiler used by the [thermodynamics checker](../thermodynamics/check_thermal.py). The proof still uses Lean's kernel and the type theory of the locked statement.
