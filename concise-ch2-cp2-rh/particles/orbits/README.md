# Which lines stay distinct when the reference direction moves?

The [ten lines at one unit label](../lines/README.md) fall into **six classes under simultaneous motions of both tables**. This count concerns sections with definite scalar responses. It depends on which observations we compare. A [live quadratic](ParticleOrbitOutside.lean) shows where that scope matters.

## What is being compared?

The [public theorem](ParticleOrbitReturn.lean) starts at the [locked input](../../polarization/RHPolarSelection.lean) and applies at every admitted scalar unit $e$. The [closed example](ParticleOrbitModel.lean) witnesses the whole conclusion. A live section is a member of the compact span with at least one nonblank reading.

* [ResolvedLine](ParticleOrbitPower.lean) asks for a live section that responds by a scalar to a whole quarter-turn. It also asks for some unit label $u$ such that **each** shared motion fixing $u$ acts by a scalar on the section. The scalar may depend on the motion and must work at every input.
* [SharedRay](ParticleOrbitTests.lean) compares $F$ to $G$ when one common motion $R$ and one nonzero scalar $a$ give $G(Rx)=aF(x)$ everywhere. Both kernel tables are preserved exactly. Only the section readings are compared up to proportionality. [Reflexivity, symmetry and transitivity](ParticleOrbitRay.lean) hold for sections.
* [FrameZeros](ParticleOrbitTests.lean) asks whether two perpendicular unit labels both read zero on the section. It searches over frames. Testing a single fixed pair could miss the two zeros.

The reference $u$ may move. The unit $e$ of the comparison remains fixed throughout. The question of which distinctions survive the shared motions comes from the [earlier paper](../../../papers/particles-compact-dual/tex/main.tex#L245). No particle labels, group classification or list of states enters these observations.

## The six classes

Write $A,B$ for two readings that together [recover the full pairing](../primitive/README.md). The entries of each row are the representatives from the previous ten-line construction that become equivalent. Every row is realized.

| Order $j$ | Operator gain $b$ | Perpendicular zeros | Representatives |
| ---: | ---: | :---: | --- |
| 0 | $1$ | No | $1$ |
| 1 | $1/2$ | No | $A,B$ |
| 2 | $0$ | No | $A^2,B^2$ |
| 2 | $0$ | Yes | $AB$ |
| 3 | $-1/2$ | No | $A^3,B^3$ |
| 3 | $-1/2$ | Yes | $A^2 B, AB^2$ |

[Moving the reference](ParticleOrbitReference.lean) pulls a section back to the original unit. Conjugation carries its whole set of fixing motions along. The [transport equivalence](ParticleOrbitTransport.lean) then identifies resolved sections exactly with the transported lines of the earlier thermal projection reports. The order comes from the response to the whole quarter-turn. The previous [contrast calculation](../contrast/README.md) supplies $2b+j=2$. The public proof also recovers the critical comparison for completing a primitive reading to a pair. That comparison and the existence of a scalar response are separate conclusions.

One [shared swap](ParticleOrbitSwap.lean) exchanges the entries in each two-element row and fixes the two singletons. This works simultaneously, even with exact section readings. The [zero test](ParticleOrbitZeros.lean) is preserved under all shared motions and nonzero common factors. The [product patterns](ParticleOrbitPatterns.lean) distinguish the mixed and pure powers. The [cover](ParticleOrbitCover.lean) and [all fifteen exclusions](ParticleOrbitDistinct.lean) prove the count. For any two resolved sections, [equality of the measured gain and agreement of the zero test](ParticleOrbitClass.lean) are necessary and sufficient for equivalence.

For every admitted [partner reversal](../partners/README.md) giving the unit at all paired cells, the [partner](ParticleOrbitPartners.lean) is unique as an output graph, resolved and in the same class. The motion comparing it to its source can depend on the section. This result does not identify a reversal with a single shared motion on all sections.

## A live state outside the six

Consider $P=A^2+AB=A(A+B)$. [The construction](ParticleOrbitOblique.lean) gives a live member of order two. Its gain is therefore zero. It vanishes at $f$ and $e-f$ in the recovered frame and reads the unit at their sum $e$. This violates [closure of the zero set under addition](ParticleOrbitAdditive.lean), which every transported square satisfies. Its two zero directions are oblique, so it cannot vanish on a perpendicular pair either. Thus it misses both quadratic classes **for every choice of reference**.

The issue for particle selection is whether a recovered constraint singles out sections with the response property, or requires other states too. The datum already supplies the counterexample. Discarding it just because the list would then have six entries would impose a new selection rule. A test suggested by the example is whether two primitive readings that individually admit completion yield a resolved product precisely when proportional or jointly recovering the pairing. This implication remains open here. No class has been identified with a physical particle.

## Verification

Run the [preceding checks](../lines/README.md#verification) and then from this copy run

```sh
python3 -B particles/orbits/check_orbits.py
python3 -B particles/orbits/test_orbits.py
```

The checker compares the saved closure, all upstream records, inputs and sources. Use `--prepared` on the checker to rebuild these modules against source-matched local proof data and replay the general and example proofs from an empty kernel. Use `--replay` to rebuild the earlier particle modules as well. Both require the [prepared compiler and base proof data](../README.md#verification-of-the-scaling-and-shell-results). The exact examples in the tests contribute no proof terms.

The general proof uses recovered scalar operations, row agreement and quantification over relations. Only the separate closed example reaches the earlier field construction and host natural numbers through `polar_closed`. Lean's logic and kernel remain part of verification. The [development guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) tracks the longer-term elimination goal.

### Results

The [recorded replay](../../verification/particle-orbits/replay.txt) rebuilt 22 modules against 382 source-matched upstream modules. All 35 new theorems and five definitions report empty axiom lists. The three input domains matched `polar_select`, the closed instance has no open binders and the independent checker rejected the corrupted proof. All nine tests passed, including five exact calculations and four tests of the audit. The datum lock, thermal checks and preceding line checks passed. All 3,278 files compared against the thermodynamics commit `64f7a1f6` and the four core files compared against the critical-line commit `4fe8bb34` were unchanged.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| [Public result](ParticleOrbitReturn.lean#L36) | 3,853 | 3,199 |
| [Closed instance](ParticleOrbitModel.lean#L30) | 7,107 | 5,642 |
| Combined general proofs excluding host natural numbers and the field model | 4,016 | 3,342 |
| Complete replay including examples | 7,282 | 5,797 |

One worker ran at a time under the 9,536 MiB guard. The largest observed RSS in the replay was 1,093,056 KiB. Three samples were unavailable, so that figure is a sampled maximum.
