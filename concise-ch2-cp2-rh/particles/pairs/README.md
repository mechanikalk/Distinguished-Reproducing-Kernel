# Can a state have exactly two different partner lines?

The [question about self-partners](../products/README.md) compares each output to the original line. Here the partner may lie on a different line. Fix a live section $H$ in the compact span. Let $J$ range over all reversals returning the unit on both tables. Write $H_J$ for its partner, so $H_J(Jx)=H(x)^*$.

The [public statement](ParticlePairReturn.lean) compares five observations of the same $H$.

* At most two lines cover the outputs $H_J$.
* One line covers all those outputs.
* $H$ has a single order $j$ under scaling.
* The [operator selected by order agreement and vanishing projection trace](../contrast/README.md) acts on $H$ by a single gain $b$.
* A [minimal family invariant under the shared motions](../sectors/README.md) contains $H$.

[The two cover tests](ParticlePairTests.lean) use proportionality at every input. The line representatives are arbitrary members of the span. Liveness means that at least one reading is nonblank. Both tables retain their exact values throughout.

## Why two output lines reduce to one

1. Start with any admitted $J$ and any quarter-turn $i$. The [recovered square root](ParticlePairStep.lean) gives $h^2=i$. Its norm squares to one. The recovered rule for sums of real squares excludes minus one, so $h$ has unit norm.
2. Examine $J,hJ,iJ$ together. Under a two-line cover, two of their partners [must lie on the same line](ParticlePairThree.lean). Liveness permits [cancellation](ParticlePairScale.lean) of the common reference. If the two reversals are $R,pR$, the [phase comparison](ParticlePairPhase.lean) evaluates both at $Rx=(pR)(px)$. The section has a scalar response to $p$. Here $p=i$ or $p=h$, and in the second case [composition](ParticlePairTwice.lean) gives the response to $i$.
3. The earlier quarter-turn calculation forces [one order](ParticlePairOrder.lean). Conversely, at a single order [changing the reversal](ParticlePairGlobal.lean) changes the entire partner by one multiplier. This proves the first three tests equivalent without choosing an order.
4. The [gain](ParticlePairGain.lean) and [minimal family](ParticlePairAtom.lean) comparisons give independent ways of detecting that order. The family is unique by membership on every section. The order fixes $2b+j=2$, and the two census reports are $j+1$ and $(j+1)^2$.

## What is exchanged?

Fix a passing $H$ and any reference reversal $J$. Set $S=H_J$. For each allowed reversal $Z$, [both outputs](ParticlePairExchange.lean) obey

$$
H_Z=aS,\qquad S_Z=a(-1)^j H,\qquad aa^*=1.
$$

The two multipliers are [unique up to row agreement](ParticlePairCompare.lean). They can depend on the reversal. The line of $S$ coincides with that of $H$ [exactly when](ParticlePairKeep.lean) every reversal keeps the original line. Thus one output line can give a two-way exchange between two distinct lines.

| Order | Gain | Census | Can the partner differ from the original line? | Can it agree? |
| ---: | ---: | ---: | :---: | :---: |
| 0 | $1$ | $1,1$ | No | Yes |
| 1 | $1/2$ | $2,4$ | Yes | No |
| 2 | $0$ | $3,9$ | Yes | Yes |
| 3 | $-1/2$ | $4,16$ | Yes | No |

The table combines [existence of distinct partners](ParticlePairWitness.lean) with the [classification of self-partners](../products/ParticleProductReturn.lean). In order two, the perpendicular product $AB$ keeps its line. The oblique product proportional to $A(A+B)$ has a distinct partner and lacks the scalar response needed for the [six classes](../orbits/README.md). Conversely, for each fixed reversal there is [a mixed section](ParticlePairOutside.lean) that it fixes exactly and whose partners over all reversals admit no two-line cover.

## Scope for particles

The [earlier paper](../../../papers/particles-compact-dual/tex/main.tex#L215) motivates asking what a simultaneous action on the components can detect. Here a pair of lines, a minimal family, and a class under motion describe different observations. No condition on partner count is added to the [datum](../../polarization/RHPolarSelection.lean). The comparison does not require every section to have definite gain. The [closed instance](ParticlePairModel.lean) includes both the passing and failing examples.

The [primitive family](../operators/README.md) is distinguished by the absence of live products of variable families. Every single-order section, including the oblique product, passes the present partner test. Thus partner exchange alone does not distinguish that primitive family. A separate question is what additional observation of the recovered tables would force a particular set of states to be elementary. No external identification, mass, spin or charge follows here.

## Verification

Run the [product checks](../products/README.md#verification) first. From the root of this copy run

```sh
python3 -B particles/pairs/check_pairs.py
python3 -B particles/pairs/test_pairs.py
```

The checker compares the saved proof graph and input domains with the upstream inventories. The `--prepared` option rebuilds this package against source-matched dependencies. The `--replay` option also rebuilds the earlier particle modules. Both require the [prepared compiler and proof data](../README.md#verification-of-the-scaling-and-shell-results). The exact arithmetic tests supply no Lean proof data. The general proof uses recovered scalar operations and quantifies over relations. Only the separate closed example uses host natural numbers and a field model through `polar_closed`. Lean's logic and kernel remain part of verification.

### Verified results

The [recorded replay](../../verification/particle-pairs/replay.txt) rebuilt 17 modules against 435 prepared dependencies. The 21 theorems and two definitions each reported an empty axiom list. All three input domains matched `polar_select`, the closed theorem has no open binders, and the independent kernel rejected the corrupted proof. All nine tests passed.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| [Public theorem](ParticlePairReturn.lean#L38) | 3,914 | 3,256 |
| [Closed example](ParticlePairModel.lean#L30) | 7,168 | 5,699 |
| Combined general proofs without host natural numbers or the field model | 4,075 | 3,398 |
| Full replay with examples | 7,343 | 5,855 |

One worker ran under the shared 9,536 MiB allocation and RSS guard. The largest recorded RSS was 1,042,784 KiB. Four samples were unavailable. One check stopped on a zero reading and succeeded on retry under the same guard. The [thermodynamics replay](../../verification/particle-products/thermal-replay.txt) also matched its original inventory.
