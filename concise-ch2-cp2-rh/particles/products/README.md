# Which lines survive every partner reversal?

The [previous six classes](../orbits/README.md) concern sections with a definite response to motions fixing some unit label. We now start with **every live section in the compact span**. A live section has at least one nonblank reading. We ask which ones keep their scalar line under all simultaneous reversals returning the unit on both faces.

The answer consists of **two distinct classes under shared motions**. The constant line is one. The other is the product $AB$ of two primitive readings that together recover the whole pairing. In particular, there is only one nonconstant class for this observation. The order, the gain, the two factors and the existence of a reference direction all follow in that class.

The [public theorem](ParticleProductReturn.lean) starts with the positive entry and two local return equalities of [polar_select](../../polarization/RHPolarSelection.lean). The [closed model](ParticleProductModel.lean) witnesses the full statement. The earlier paper's [distinction between actions on components and on a recovered state](../../../papers/particles-compact-dual/tex/main.tex#L215) prompted the question. Its groups, particle names and representation lists supply no inputs.

## Keeping a line and moving a line

For a simultaneous reversal $J$ we have a unique [partner](../partners/README.md) of $H$ with
$H_J(Jx)=H(x)^*$. The test [KeepsPartnerLine](ParticleProductTurn.lean) asks whether for every such $J$ there is a scalar $a_J$ with $H_J(x)=a_J H(x)$ for **all** $x$. The multiplier is allowed to depend on $J$. Liveness forces it to be nonzero. This test does not move the reference direction to match the partner.

To compare *different* passing lines, [SharedRay](../orbits/ParticleOrbitTests.lean) allows a common motion of both tables followed by one nonzero factor on the section. The kernels and their unit remain exact. The two comparisons serve different purposes. A partner can be in the same orbit as its source while lying on a different line.

## How the two classes are forced

1. **Compare two reversals on the same section.** Take any admitted reversal $J$ and either quarter-turn $i$. The earlier phase theorem gives the reversal $iJ$. If both partners are proportional to $H$, [cancellation](ParticleProductTurn.lean) gives $H(ix)=(a_J/a_{iJ})H(x)$. The nonzero denominator comes from the live partner. The [whole turn](ParticleProductEven.lean) separates the orders of the compact span. The sign on double reversal rules out both odd orders. Order zero gives the constants.
2. **Find a zero in order two.** The complete quadratic chart reads $a+bs+cs^2$. When $c=0$ the omitted direction is blank. Otherwise [complete the square](ParticleProductRoot.lean) using recovered division and `rr_root`. The [reciprocal diagonal](ParticleProductUnit.lean) scales the resulting nonblank point to unit norm. [Homogeneity preserves the zero](ParticleProductZero.lean). No root, field, chosen label or factorization enters as a premise.
3. **Recover the second zero.** If the partner stays on the original line, it takes the first blank unit label to a perpendicular blank unit label. Conversely, a [blank perpendicular pair](ParticleProductDual.lean) transfers to the partner in either order. A [quadratic vanishing at both endpoints](ParticleProductAxis.lean) has only its mixed coefficient left. [Two such readings are proportional](ParticleProductSame.lean) on the whole plane. The [partner multiplier](ParticleProductReverse.lean) is unique up to row equality and has norm one.
4. **Recover the product and thermal position.** The two blank labels form a frame. Their separate readings reproduce the pairing. [Their product](ParticleProductRecover.lean) agrees with the original section up to one nonzero factor. Independently, transporting the two blank directions to the unit frame gives the [balanced thermal projection](ParticleProductThermal.lean). Its report $n$ and its complement coincide, so $n+n=2$ and $n=1$. All properties are compared on the same section. The selected operator has gain zero there.
5. **Check both directions.** [Every section in either orbit passes](ParticleProductStable.lean). For any fixed $J$, the two tests at $J$ and $iJ$ [suffice](ParticleProductTwo.lean). A [single reversal is insufficient](ParticleProductSingle.lean) even when the partner agrees exactly. Adding the constant unit to a live quadratic fixed by that reversal gives a section with two different orders.

## What happens to the oblique example?

The [critical comparison](../primitive/README.md) characterizes when a primitive reading admits a completion. [Arbitrary first-order readings have a product](ParticleProductMake.lean) with a [unique output graph](ParticleProductUnique.lean). For two individually completable readings, the following tests concern their product.

| Relation of the two readings | Zero set | Scalar response at some common direction | Line kept by every reversal |
| --- | --- | :---: | :---: |
| Proportional | Closed under addition | Yes | No |
| Recover the pairing together | Contains a perpendicular unit frame | Yes | Yes |
| Neither | Neither property | No | No |

The [addition test](ParticleProductAdditive.lean) and the [frame test](ParticleProductFrame.lean) recover the two relations separately. The [classification](ParticleProductClass.lean) proves that the product has a scalar response at some reference precisely when one reference works for both factors. The [reversal test](ParticleProductLine.lean) separates the two successful cases. The [witness](ParticleProductWitness.lean) holds the first reading fixed across all three outcomes. The oblique second label has both coordinates $(1+i)^{-1}$ in a recovered frame. [The norm calculation](ParticleProductTilt.lean) gives it unit norm. Individual criticality is thus insufficient for joint recovery even with normalized labels.

## Scope and dependencies

The proof selects the nonconstant class **when the partner preserves the line**. The datum supplies the reversal family, the test, its solutions and examples that fail it. Charged or paired states whose partner is distinct could matter as well. The next question is which relations require an individual line to be preserved and which require a collection of lines to be preserved together. No interpretation as a physical species, mass, spin or charge follows here.

The sole upstream Lean import at the package boundary is `ParticleOrbitReturn`. The [audit](check_products.py) checks direct imports, transitive suppliers, the earlier inventories, the three input domains and the closure of the example. [Negative controls](test_products.py) remove suppliers and insert conclusions into earlier observations. Arithmetic and comparisons in the general proofs use the recovered operations and equality of rows. The closed instance alone reaches the existing constructed field and host natural numbers through `polar_closed`. Quantification over relations, Lean logic, elaboration and the trusted kernel remain on the [elimination list](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

## Verification

From the separate compact-dual copy, run the [preceding checks](../orbits/README.md#verification) and then

```sh
python3 -B particles/products/check_products.py
python3 -B particles/products/test_products.py
```

Use `--prepared` on the checker to rebuild this package with matching prepared dependencies and replay both closures in independent empty kernels. The `--replay` option also rebuilds the preceding particle modules. Both need the [prepared compiler and base data](../README.md#verification-of-the-scaling-and-shell-results). The exact arithmetic examples use no floating-point comparisons and provide no Lean proof terms.

### Results

The [recorded replay](../../verification/particle-products/replay.txt) rebuilt all 31 modules against 404 matching prepared dependencies. The 37 theorems and one observation each reported an empty axiom list. All three input domains matched `polar_select`. The independent kernel rejected the corrupted existence proof, and all 12 tests passed. The general proof and closed model were both replayed.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| [Public theorem](ParticleProductReturn.lean#L33) | 3,890 | 3,235 |
| [Closed example](ParticleProductModel.lean#L30) | 7,144 | 5,678 |
| Combined general proofs without host natural numbers or the field model | 4,053 | 3,378 |
| All proofs including examples | 7,320 | 5,834 |

The highest observed RSS was 1,044,368 KiB under the shared single-worker 9,536 MiB guard. One sample was unavailable. The datum lock, its seven tests, the saved thermodynamics check and 134 thermal tests passed. The preceding particle inventories through the orbit package matched. All 3,278 files from the thermodynamics checkpoint `64f7a1f6` and four original files from `4fe8bb34` matched byte for byte.

A separate [fresh thermodynamics replay](../../verification/particle-products/thermal-replay.txt) rebuilt 682 source files, replayed 7,858 declarations in an empty kernel and matched all 6,352 saved theorem statements. The original binder check passed and the corrupted proof was rejected. The sampled maximum was 1,322,512 KiB. There were 91 unavailable RSS samples. Ten guarded runs stopped on a zero reading and succeeded on retry with the same limits.
