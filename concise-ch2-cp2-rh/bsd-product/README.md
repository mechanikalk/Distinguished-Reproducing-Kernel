# Two ways to read the same coefficients

The [joint result](BXReturn.lean) starts from the [original comparison table](../polarization/RHPolarSelection.lean#L46). It keeps the same turn, cubic, measured point counts, exchange test and trace zero as [the local result](../bsd-local/BQReturn.lean). The new question is whether **one prime at a time** and **all copies of a prime at once** give the same answer at every positive index.

## What is forced, and what is chosen?

Use the cubic $Y^2=X^3+8$ selected in the [earlier comparison](../bsd/IDENTIFICATION.md). At each prime $p$ let $N_p$ count its points, including the one at infinity. The [calibration](../bsd-local/BQPrime.lean) selects $z=-N_p$ and trace $T_p=1+p-N_p$. The two partial derivatives vanish together at a point [exactly at two and three](../bsd-local/BQCritical.lean).

We ask about the product **omitting the critical reductions**. This convention sets every coefficient at a positive multiple of either critical prime to zero. It defines the question. The criterion for which primes are critical and the counts at good primes come from the cubic.

[The second reading](BXSecond.lean) tests this choice on the very graph where the exchange detects the simple zero. At two the displacement is $-3$. The trace gives zero on the first repetition, in agreement with the omitted factor. Continuing the column gives $-2$ on the next repetition. The product with the factor omitted gives zero at four. Lean proves that the second column value cannot be a product value there. The original column rule alone therefore cannot justify that convention. For this particular curve the [classical local data](https://www.lmfdb.org/L/EllipticCurve/Q/576/e/) have trivial factors at two and three. Using those data to identify the full L-function is an external step.

## Exact agreement at all positive indices

[The product](BXProduct.lean) starts with $(1,1)$. Each step includes a prime, a positive exponent $k$ and a count $a$ with $p\nmid a$. If the index is $p^k a$, multiply the answer at $a$ by the first entry of the repeated column at $p$, or by zero for an omitted factor. The column starts at $(1,1)$ and updates by $h'=h+zu$, $u'=pu+h'$. No order on primes appears in the definition.

[The one-prime rule](BXRule.lean) knows neither the power decomposition nor the column. It starts with the same unit. At a regular prime it requires

$$
a_{pm}=T_p a_m\quad (p\nmid m), \qquad
a_{p^2m}+p a_m=T_p a_{pm}\quad (m\ge1).
$$

It also omits the critical factors. The two formulas use only multiplication, addition, divisibility and the observed count. Both descriptions use equality of rows throughout.

The proof has three parts.

1. [The full power](BXBlock.lean) is fixed by [multiplicity](../number-theory/CountExponent.lean). [Removing it](BXStrip.lean) works even when another prime was read last. Commuting the two multiplications preserves both outputs. Only positive **indices** are cancelled, so zero coefficients present no exception. This gives [existence and uniqueness up to row agreement](BXUnique.lean).
2. [Separate a chosen prime](BXSeparate.lean), including the case where its exponent is zero. [Advance its column](BXAttach.lean) twice while keeping the cofactor unchanged. The [two-step identity](BXAdvance.lean) now follows from the column recurrence. Thus the product satisfies the one-prime rule.
3. [Descend on the index](BXLeast.lean). Every relation satisfying the one-prime rule must contain every pair produced by the product. Conversely the product itself is one such relation. Hence a pair belongs to the product if and only if every relation satisfying the rule contains it. A competing relation may have extra outputs. If it is single-valued up to row agreement, it agrees on every positive index.

[The coefficient theorem](BXReturn.lean#L22) also gives $a_{mn}=a_ma_n$ for coprime indices and $|a_m|\le m$ without any order on prime factors. The latter follows by multiplying the [bounds on the repeated column](../bsd-local/BQPower.lean). No bound or multiplicativity is built into either description.

## What this identifies for BSD

For a good prime, the recurrence and unit value identify the coefficients of the reciprocal polynomial $1/(1-T_p X+p X^2)$ by direct multiplication. In the usual language of the [classical conjecture](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf), this is the coefficient calculation for the product over good primes. Lean works with each finite index, without assuming a convergent infinite product or an analytic continuation.

[The order comparison](ORDER.md) now uses the first few counts and the bound at every index to derive both the sign and positivity of the central derivative. This ordinary argument uses modularity, the conductor and the local factors at two and three. It is separate from Lean. The [earlier derivative estimate](../bsd-local/ANALYTIC.md) also works when the sign is supplied. The [paper](https://zenodo.org/records/20807682) asks for an order comparison on the same curve. The general rank equality and refined leading coefficient formula remain open here.

## Verification

[The checker](check_product.py) pins the [local proof](../verification/bsd-local/summary.json). It checks that the one-prime rule does not consult the column, the multiplicative product or the bound. It also checks that the product definition does not assume the one-prime rule, coprime multiplicativity or the bound. [The closed example](BXModel.lean) uses the public theorem. [The tests](test_product.py) compare the two calculations at every positive index through 1,024, permute the full powers and challenge altered dependency records.

~~~sh
python3 -B bsd-product/check_product.py --replay
python3 -B bsd-product/check_product.py --inventory
python3 -B bsd-product/test_product.py
~~~

The [fresh replay](../verification/bsd-product/replay.txt#L2670) compiled 568 modules, including 16 here. All 38 new theorems and seven definitions reported no axioms. The general theorem used 4,776 declarations including 3,860 theorems, independently of Lean natural numbers and the field model. The kernel checked the three binder domains against the original input and rejected a corrupted proof. The [inventory with the closed witness](../verification/bsd-product/summary.json) covers 8,028 declarations and 6,301 theorem statements. There are 82 inherited host declarations and 14 project primitives. Full foundational independence remains open.

The first incremental build exposed a missing local import in BXSecond, corrected before replay. The memory guard discarded one compilation of BXCount in that build. It also stopped the first full run at the final kernel check after earlier retries for HRLaw and BHUnder. We discarded that run. The fresh replay above succeeded under the same guard, with one successful retry at BSRelation. The inventory comparison, 12 new tests and 321 earlier tests passed.
