# BSD for short integral equations

**[BUBSD](BUClaim.lean) is the open rank equality.** It compares two readings at every depth for every nonsingular short integral equation. [bu_return](BUReturn.lean) constructs the readings and proves a reduction to a one-step question. It leaves that question open. [The identification in ordinary coordinates](IDENTIFICATION.md) explains why the range covers every elliptic curve over the rationals.

Start with just one difference, on the rows of [the original datum](../polarization/RHPolarSelection.lean#L46),
$$
z=x^3+Ax+B-y^2.
$$

| Where we read it | Question | Result |
| --- | --- | --- |
| At one rational pair | Is $z$ blank? | [BUPoint](BULine.lean) |
| At a prime | Does the square of each cleared difference vanish modulo $p$ whenever the clearing factor is prime to $p$? | [BUProbe](BUProbe.lean) |
| At a cell in the grid | Does this cell enter the prime count? | [bu_cell](BUProbe.lean) proves this is exactly the preceding test. |
| Across primes | Does the same rational pair pass at all retained primes with a nontrivial cube root of unity? | [bu_detect](BUDetect.lean) proves this is equivalent to the first test. |

The [Zenodo paper](https://zenodo.org/records/20807682) asks what follows from the same local nodes on the two sides. The PDF in the [local manuscript](../../papers/bsd-compact-dual/claims.md) has the same MD5 as the deposit, `926b22d1b36a7537ae8f097962c17bd2`. The exact comparison above fixes the candidate before varying the prime. A count alone gives no witness that the same pair passed everywhere.

## How a miss is found

Clear $z$ by a positive count $d$, giving the signed count $u=dz$. If $z$ is live then $hdu^2$ is a positive count for every positive $h$. [The earlier rotation proof](../bsd-rotation/BTSupply.lean) supplies a prime with a nontrivial cubic return which misses this product. It misses $h$, so it was retained. It misses $d$, so this clearing can be used. It misses $u^2$, so the probe fails. Conversely, a blank difference passes every allowed clearing.

The [finite check](readings.py) on $y^2=x^3-x+1$ changes the ordinate of $(1/4,7/8)$ by the product of all primes through 31. All retained probes through 31 still pass. The first detecting prime in this test is 37, where the projective count is 36. A different point can pass even when the proposed pair fails. This is a test of a fixed pair, with no inference from local solubility to the existence of rational points.

## What counts as another direction?

The [earlier family](../bsd-order/README.md) has an anchor and a companion. Here we use only rational positions on the given cubic. [BULine](BULine.lean) tests one common line and the sum of the three abscissas. Both signs at a position are kept together. Begin with no affine positions. A closed reading respects agreement of rows and always includes the third position when it includes two on such a line.

Write $C[x]$ for what every closed reading containing $C$ and $x$ must include. Suppose $x$ has actually occurred and lies outside $C$.

* For every $y$ in $C[x]$ outside $C$, find $z$ in $C[y]$ outside $C$ for which $C[z]$ fails to recover $y$.
* Equivalently, for every closed $H$ with $C\subsetneq H\subseteq C[x]$, find a closed $I$ with $C\subsetneq I\subsetneq H$.

[bu_interval](BUInterval.lean) proves both implications. At each proper inclusion one needs a witness to strictness. [bu_fixed](BUChain.lean) proves that the last generator can be replaced through arbitrarily many such strict decreases while keeping the depth unchanged. This distinguishes repeated generation within one direction from a new direction. [bu_advance](BUChain.lean) characterizes reaching the next depth.

[bu_example](BUExample.lean) tests every nonzero signed $A$ with $B=0$, including $A=1$ in the public conclusion. The mask is live and $(0,0)$ is on the curve. Its closure consists exactly of the blank abscissa, so this point cannot contribute a first direction. This makes no assertion about other points on the same equation.

## What survives counting?

[bu_mask](BUMask.lean) supplies $h=6(4A^3+27B^2)^2$ uniquely up to row agreement. The rank question excludes $h=0$. The construction of the readings works even there. [bu_count](BUCount.lean) uses the [existing division grid](../bsd-local/BQCell.lean) and the number theory scan, then adds one for infinity. At $p\nmid h$, repeat the [RH column](../RHPrimeOrder.lean) displaced by minus this count. At $p\mid h$, every positive power contributes zero. [bu_data](BUData.lean) proves totality and uniqueness up to row agreement even when the order of the full prime powers varies. [bu_strip](BUStrip.lean) removes a common power without dividing by its coefficient.

[bu_reading](BUReading.lean) now applies the original [divisor passes](../bsd-order/BOScan.lean) and the double running sum. At every retained prime, the count plus the depth-$j$ reading is $1+p+j$. Every multiple of an omitted prime starts at zero. Agreement of the double running sums at every positive endpoint on a fixed input recovers the depth. The [complexity comparison](../bsd/README.md#what-survives-a-repeated-reading) motivates asking which distinctions survive each repeat. This recovery concerns exact totals. Smallness on an eventual tail is a separate property.

## Public result and proof boundary

The [locked theorem](BUReturn.lean) starts at the three domains of [polar_select](../polarization/RHPolarSelection.lean#L46). At each positive diagonal the solution supplies the origin, unit and tables. The earlier [BOResult](../bsd-order/BOReturn.lean) holds at these same representatives. The general comparison applies to every pair of signed coefficients at this unit, without selecting one equation by fiat. It includes the concrete example and the equivalence of [the universal question with its one-step form](BUGeneral.lean). Recording follows the proof. [bu_model](BUModel.lean) uses the closed model to witness the whole conclusion.

The short equations, prime omissions and size test are exploratory choices of readings. The proofs establish the comparisons above. They do not force those choices to be unique among possible questions. The external identifications of subgroups, free rank, analytic continuation and central order are given [separately](IDENTIFICATION.md). The remaining task is to prove the initial size test and the equivalence between a further small divisor pass and a further independent point. No rule equating these is supplied as an input.

## Verification

From the project root run

~~~sh
python3 -B bsd-general/check_general.py --build
python3 -B bsd-general/check_general.py --replay
python3 -B bsd-general/check_general.py --inventory
python3 -B bsd-general/test_general.py -v
~~~

The [fresh replay](../verification/bsd-general/replay.txt#L3368) compiled all 765 source modules, including 21 for this package. All 52 new theorems and 30 definitions reported no axioms. The checker compared the three binder domains of [bu_return](BUReturn.lean#L38) with the locked theorem and rejected a corrupted proof. The general kernel checked 5,270 declarations including 4,220 theorems without Lean natural numbers or the field model. With the closed instance it checked 8,522 declarations including 6,661 theorems in an empty kernel.

The [inventory](../verification/bsd-general/summary.json) records 82 inherited host declarations, 14 project primitives and 13 generated recursors in the general proof. Types, quantification over predicates, the inherited logical rules, reduction and kernel checking still rely on Lean. The closed model uses the tower indexed by Lean natural numbers. No external numerical result or analytic theorem is an input to the proofs.

The first kernel run succeeded and the inventory script then failed to find the inherited order predicate among the new declarations. The corrected checker audits its dependency closure separately. The full rerun, saved inventory check, [five evidence tests](test_general.py), [six numerical tests](readings.py) and 431 preceding regression tests passed. The numerical checks cover sample observations only, including agreement with earlier coefficients and totals through 1,000 for four members of the anchored family.
