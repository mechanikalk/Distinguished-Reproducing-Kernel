# Which individual readings can reproduce the pairing?

The [earlier product calculation](../operators/README.md) identifies a unique variable family which contains no live product of two variable families. It leaves open how to recognize a member of that family when given just one section. Here a section means an arbitrary member of the span of the actual compact kernel columns. Different orders can be mixed in the same section.

The [public statement](ParticleSquareReturn.lean) starts with the same positive entry and two return equalities as [polar_select](../../polarization/RHPolarSelection.lean). The [closed example](ParticleSquareModel.lean) witnesses the full conclusion. The [earlier paper](../../../papers/particles-compact-dual/tex/main.tex#L215) motivates testing a recovered state and its components together.

## Squaring a single section

Ask whether the pointwise square $F^2$ is another section of the same span. The square is the product using the recovered multiplication at each input. It differs from the norm $FF^*$.

* With no origin condition, [the exact answer](ParticleSquareAffine.lean) is $F(x)=a+\langle x,u\rangle$. Both $a$ and $u$ are unique as rows. [Subtracting the origin reading](ParticleSquareCenter.lean) preserves the square test in both directions.
* If $F(0)=0$, [the answer](ParticleSquareExact.lean) reduces to $F(x)=\langle x,u\rangle$. This selects precisely the family previously distinguished by absence of live products. The [operator](../contrast/README.md) acts on it by the recovered half. The zero section is included.
* For a live section whose square stays in the span, the [exchange criterion](ParticleSquareExchange.lean) is equivalent to the origin check. All partners fit in at most two output lines and the original line fails to contain them all. The [partner calculation](../pairs/README.md) reduces those output lines to one. No partner restriction enters the proof about squares.

### How the higher orders disappear

For centered $F$, write $F(sx)=sb+s^2c+s^3d$ on an arbitrary ray using the [existing column expansion](../ParticleSpan.lean). If $G=F^2$ stays in the span, it also vanishes at zero. Its even part on that ray is $s^2 C$. [Comparing opposite inputs](ParticleSquareSample.lean) and using the [even part of the square](ParticleSquareEven.lean) gives

$$
s^2 C=(s^2 c)^2+s^2(b+s^2d)^2.
$$

Write $v=s^2$. Every nonzero scalar $v$ occurs by the recovered square-root theorem. [Cancellation](ParticleSquareRay.lean) gives $C=v c^2+(b+v d)^2$. Comparing $v$ and $-v$ gives $C=b^2+v^2d^2$. Applying this at the unit and at either quarter-turn forces $d^2=0$, and then $c^2=0$. [The argument](ParticleSquareSlope.lean) uses the recovered absence of zero divisors. It requires no choice of a positive root or an external coefficient field. Thus [the reading scales linearly](ParticleSquareLinear.lean) on every ray. The primitive label theorem recovers $u$ in $\langle x,u\rangle$ from the whole section. Conversely, the product construction supplies a compact square for every such reading.

## When one unit comparison suffices

For any allowed reversal $J$ returning the unit on both faces, let $G$ be the unique partner of $F$, so $G(Jx)=F(x)^*$. For any one unit input $x$, [the following tests together](ParticleSquareDiagonal.lean) are equivalent to reconstruction of the entire pairing.

1. $F(0)=0$.
2. $F^2$ belongs to the compact span.
3. $F(x)F(x)^*+G(x)G(x)^*=1$.

In fact, after the first two tests the third left-hand side equals $\langle u,u\rangle$ for the recovered label of $F$. A preimage of $x$ under $J$ supplies the perpendicular unit direction for the frame expansion. The sum of the two norms is therefore independent of the chosen unit input. Once it holds the same two sections satisfy, at **every** $p,q$,

$$
F(p)F(q)^*+G(p)G(q)^*=\langle p,q\rangle.
$$

[If any completion exists](ParticleSquareComplete.lean), every allowed reversal supplies one. This selects the same labels as the critical spread, reflected column readings and null comparison in the [primitive calculation](../primitive/README.md). The origin check can also be replaced by the exchange criterion on live sections. These are tests of a candidate. No requirement that all sections pass is imposed on the datum.

**Existence and exclusion.** For every allowed reversal the unit evaluation has a distinct partner and the two recover the pairing. Its [quadratic square](ParticleSquareOutside.lean) and that square's partner give the same readings $1,0$ at the unit and vanish at the origin. The quadratic cannot be completed. Squaring it again would leave the compact span.

**Uniqueness under simultaneous motion.** For any two ordered pairs $(F,G)$ and $(A,B)$ recovering the pairing, [the graph](ParticleSquareMotion.lean) matching both outputs exactly,

$$
R(x,y)\iff F(x)=A(y)\ \land\ G(x)=B(y),
$$

is a shared motion of the two kernel tables. It is the unique motion matching both outputs. There is one orbit of complete ordered pairs. The representatives and the choice of reversal can vary. No rescaling of either table or of the two readings is used.

## Scope and checks

The calculation addresses elementary readings in the compact span. Whether the internal multiplication represents physical composition, which other observations distinguish species, and the physical interpretation of spin, charge and mass remain open. One further question is whether exact diagonal agreement at every input already forces the square test.

Run the [partner checks](../pairs/README.md#verification) first, then from the root of this copy run

```sh
python3 -B particles/squares/check_squares.py
python3 -B particles/squares/test_squares.py
```

Use `--prepared` to rebuild the new Lean modules against source-matched upstream proofs and replay the recorded closures in independent kernels. Use `--replay` to include rebuilding the earlier particle packages. Both use the [prepared compiler and base data](../README.md#verification-of-the-scaling-and-shell-results). The [exact tests](test_squares.py) are independent of Lean proof construction. The isolated model uses the earlier field construction and host natural numbers through `polar_closed`. The general result uses recovered arithmetic. Lean logic and kernel verification remain part of the [foundation boundary](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

### Verified results

The [recorded replay](../../verification/particle-squares/replay.txt) rebuilt 15 modules against 452 prepared dependencies. All 22 new theorems reported an empty axiom list. No new mathematical definitions were needed. The three binder domains matched `polar_select`, the closed example has no open binders and the independent kernel rejected the corrupted proof. The ten tests passed, including the mutation that removes the recovered square-root theorem from the ray argument.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| [Public theorem](ParticleSquareReturn.lean#L38) | 3,917 | 3,258 |
| [Closed example](ParticleSquareModel.lean#L30) | 7,171 | 5,701 |
| Combined general proofs without host natural numbers or the field model | 4,096 | 3,419 |
| Full replay with examples | 7,365 | 5,877 |

One worker ran under the shared 9,536 MiB guard. The largest recorded RSS in this replay was 1,012,976 KiB. Three samples were unavailable. The datum lock and its seven tests passed, as did the 134 thermodynamics tests. The [fresh thermal replay](../../verification/particle-products/thermal-replay.txt) matched the saved inventory. All 3,278 upstream files from `64f7a1f6` and four core files from `4fe8bb34` were unchanged.
