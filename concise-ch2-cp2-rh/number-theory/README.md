# Counting, rational rows and the Gaussian lattice

[The public theorem](CountReturn.lean#L28) uses the input of [polar_select](../polarization/RHPolarSelection.lean#L46) verbatim. For every allowed unit it supplies an origin, the selected solution, the number laws below and their recording by that solution. The letter Q in the Lean files denotes the contact relation. Here ℚ denotes the rational rows.

For a positive count n, consider its multiples. Is there another set of multiples strictly between this set and all counts? There is none when n is prime. Requiring a proper subset with no such intermediate set characterizes primes. So does each of four equations involving factor length, divisor count, divisor sum and the number of invertible residues. [The four tests](#four-tests-on-the-same-endpoint) are defined separately and compared at a single input.

## Which family comes first?

The arrows below show constructions on the same contact rows. Each branch names the operation used. A pair of routes to one label means that the resulting predicates were proved equivalent.

```text
Datum
└─ Recovered zero, unit, addition, product, adjoint and turn
   ├─ Unit steps starting at zero ────────────── ℕ
   │  └─ Allow both signs ────────────────────── ℤ
   │     ├─ Divide by a positive count ──────── ℚ
   │     └─ Two coordinates with a turn ─────── ℤ[i]
   ├─ Field closure of zero and one ──────────── ℚ
   │  └─ Least closure of zero under +1 ──────── ℕ
   └─ Sums and negatives of the unit and turn ─ ℤ[i]
      ├─ Intersection with ℚ ─────────────────── ℤ
      ├─ Nonnegative real rows ───────────────── ℕ
      └─ Fractions ───────────────────────────── ℚ(i)
         └─ Fixed by conjugation ─────────────── ℚ
            └─ Least closure of zero under +1 ── ℕ
```

The original definitions use counts first. The count predicate `rc_count` is the least family containing the zero row and closed under adding the unit. [Whole](../RHWhole.lean#L17) allows either sign. Then [ZRational](../RHZonalRational.lean#L18) clears a nonzero counting denominator to a signed count, while [Gaussian](../RHLattice.lean#L21) uses two signed counts and a turn.

[CountOrigins](CountLaws.lean#L20) compares that presentation with three constructions on the same rows.

| Family | Starting rows and operations | Comparison |
| --- | --- | --- |
| ℕ | Start at zero and take unit steps. | Successor exists, avoids zero and preserves and reflects equality of rows. The definition gives induction over predicates. |
| ℚ | Close zero and one under addition, negation, multiplication and inversion away from zero. | [field_rational](CountField.lean#L40) identifies this family with ZRational. Every nonzero member has a unique reciprocal up to row equality. |
| ℤ[i] | Close zero, one and a quarter-turn under addition and negation. | [grid_gaussian](CountGrid.lean#L23) identifies this family with Gaussian. Every allowed turn generates the same family. |

These are constructions inside the recovered rows. The labels denote internal analogues. In particular, ℚ(i) denotes fractions of grid rows. No comparison with an external number type is assumed. The three definitions can be given separately. The definitions of field closure and grid closure each avoid the internal counting predicate. The equivalence proofs compare with the older count-based definitions. There is a further distinction at the level of proof dependencies. The locked selection proof itself reaches `rc_count` through `rax_degree` and `raq_forward_count`. No claim of logical independence or a counting-free derivation of the full selection theorem follows.

### Recovering one family from another

- [grid_field](CountTower.lean#L24) gives ℚ as the conjugation-fixed fractions of ℤ[i]. If a nonzero Gaussian denominator d clears x to n, multiplying through by its conjugate gives a nonzero norm denominator and numerator conjugate(d) n. For fixed x that numerator is fixed and hence integral. Conversely every ordinary rational presentation is already such a fraction.
- [field_steps](CountField.lean#L83) and [grid_ratio_steps](CountTower.lean#L48) recover the same ℕ by starting at zero and allowing unit steps inside either presentation of ℚ. This uses quantification over predicates to express leastness. It does not establish first-order definability in the language of fields. The proof works inside any family containing the counts.
- [grid_count](CountGrid.lean#L55) also recovers ℕ by intersecting the lattice with the ambient nonnegative real axis. The square root may lie anywhere on the ambient fixed axis. Requiring an integral square root would miss counts.
- [grid_field_intersection](CountTower.lean#L54) gives ℤ[i] ∩ ℚ = ℤ. The half-unit lies only on the rational side and the quarter-turn only on the Gaussian side. The negative unit is integral and lies outside ℕ. These witnesses are constructed for every allowed unit and turn.

All these comparisons are pointwise equivalences of predicates. Two representatives agree by `SameRow` when their contact rows agree. No separation of names, order on names, chosen orientation, or primitive number type is supplied. For example, the earlier [Gaussian Euclidean lemma](../RHGCD.lean#L25) takes a `DistinctAxis` hypothesis. [The new proof](CountGaussian.lean#L45) instead descends on the norm of the second input. If a smaller count agrees with the predecessor only by row, the induction step applies again at that representative using every row below it. This avoids identifying the names.

## From immediate images to prime factors

The motivating question comes from the inclusion order already present in the contact geometry. A paired motion changes the image of the counting rows. An image immediately below the full set has no proper intermediate image under such motions. What changes if different sequences of these motions reach the same row?

1. [CountMotion](CountTally.lean#L19) applies one motion to the unit and the current row simultaneously. It uses the contact comparison and the image test. [count_motion_iff](CountTally.lean#L24) proves that this is precisely multiplication by a count prime. [CountImages](CountImages.lean) relates image inclusion to divisibility in reverse order.
2. [CountFactorization](CountFactors.lean#L49) starts at the unit with every coordinate zero. An immediate motion increments exactly the coordinate of the destination of the unit. This records all prime occurrences along **one path**. The graph is generated by quantification over predicates of endpoints and records. It uses no supplied list, permutation, multiset, or choice of representatives.
3. [tally_strip](CountTally.lean#L113) removes a prescribed factor regardless of its position. The prime product test finds it in the last step or in the earlier product. In the latter case commutativity lets that earlier step move to the end. The unit has no such step. [The factorization comparison](CountMultiplicity.lean#L93) proves existence exactly on the nonzero counts, uniqueness of every coordinate by row, equality of endpoints exactly when their prime multiplicities agree, and divisibility exactly when the multiplicities are ordered coordinate by coordinate.
4. [GreatestPower](CountExponent.lean) asks a different question. For which exponents does the prime power divide the endpoint? The admissible exponents are exactly the counts through the recorded multiplicity, with the maximum attained. The lower interval at a gcd is the intersection of the two input intervals. This supplies an independent test of each coordinate.
5. [CountLength](CountFactors.lean#L24) counts every step, giving Ω. Counting only steps that send the unit to the chosen prime gives its valuation. Both add on products. [motion_example](CountLength.lean#L49) realizes the paths through 2, 4, 12 and 3, 6, 12. The paths differ even though both have length three, with two occurrences of 2 and one of 3.

[PrimeWeight](CountTally.lean) is a helper for comparing sums computed on different paths. The public result supplies the two rules just described and proves their row agreement. Reproduction alone has not been shown to prefer an arbitrary weighting. The applications concern these two questions about the recovered motions.

## Euclidean arithmetic and matching residues

[CountArithmetic](CountLaws.lean#L57) supplies sums and products, decidable divisibility, gcds unique up to rows including at two zero inputs, and division with unique quotient and remainder for a nonzero divisor. Congruence respects sums and products. [Unboundedness](CountInfinitude.lean) uses a nonzero common multiple through the given bound and takes a prime divisor of its successor.

[CountRemainderLaws](CountRemainderLaws.lean) gives Bézout as two multiples separated by the gcd. Either orientation of the difference is allowed. A count has an inverse modulo a positive count exactly when the two are coprime, and all inverses agree modulo the modulus. For two positive moduli the following comparisons agree.

- Their only common divisor row is the unit.
- One count can read zero modulo the first and one modulo the second.
- Every pair agreeing at both moduli agrees at the product.

For coprime moduli and every pair of target residues, [count_crt](CountCRT.lean#L123) constructs one simultaneous solution below the product. All solutions agree with it modulo the product and it is unique by row below the product. The witnesses use moduli two and three. The repeated modulus two supplies a failing pair.

## The Gaussian test and sums of two squares

[CountQuadraticLaws](CountLaws.lean#L101) supplies a Gaussian common generator, the prime product criterion, and the relation between nonunit factorization of a count prime and its representation as a sum of two signed squares. [CountSquareLaws](CountSquareLaws.lean) compares this with the residue of the same prime, the existence of a square root of minus one modulo it, and the relation between its conjugate factors.

| Count prime | Gaussian behavior | Root of minus one and sum of two squares |
| --- | --- | --- |
| 2 | The conjugate prime factors are associates. | Both exist. |
| 1 modulo 4 | The conjugate prime factors are nonassociates. | Both exist. |
| 3 modulo 4 | The prime remains Gaussian prime. | Neither exists. |

For a prime of the form 4k + 1, [the pairing](CountPairing.lean) uses inverses up to sign on the rows strictly above one and at most 2k. [The odd interval proof](CountOdd.lean) forces a fixed row by reconnecting the partners of the last two rows. [The factor test](CountFixedRoot.lean) excludes the positive sign using the two neighboring factors. [The Gaussian construction](CountRoot.lean) takes the common generator of the prime and the row obtained by adding the turn to a root. Conversely, a sum of two squares gives a root using an inverse. The proofs construct the count primes two, three and five and Gaussian primes one plus i, three and two plus i.

[The general two-squares theorem](CountNormFactors.lean#L213) applies to every count. For a positive count, each prime congruent to three modulo four must occur evenly in its factorization, and this suffices. A norm divisible by one such prime loses two factors at a time. Conversely pairs of those factors contribute squares and all remaining primes already have norms. Zero is represented directly by two zero squares. There is no product path from the unit to zero.

## Four tests on the same endpoint

[CountRead](CountDivisorRead.lean#L25) scans consecutive rows from the unit through a given positive count x. The two channels count and add the rows that pass a test. The proof obtains the test decisions internally, then proves unique outputs even if different representatives are used. Every positive divisor is in this interval. The totient test traverses one through x, with x representing the zero residue.

[CountReadings](CountTotient.lean#L119) constructs the divisor count τ, divisor sum σ and Euler totient φ. Divisibility defines the first scan. Existence of a modular inverse defines the second. The unit gives one for all three results, including φ(1). The fourth reading is the common length Ω of all paths of immediate motions to the same endpoint.

[CountAgreement](CountAgreement.lean#L159) produces all four measurements simultaneously. For any such readings the following conditions are equivalent on **every nonzero count**, including one.

| Test | Equation or comparison |
| --- | --- |
| Image of the counting rows under multiplication by x | Immediately below the full image |
| Prime test | x is prime |
| Length of the path from the unit | Ω(x) = 1 |
| Number of positive divisors | τ(x) = 2 |
| Sum of positive divisors | σ(x) = x + 1 |
| Number of rows passing the inverse test | φ(x) + 1 = x |

The converse proofs revisit the earlier prime evaluations. [divisor_detect](CountAgreement.lean#L83) removes the final hit at x. Either divisor equation forces the earlier hits to consist solely of the unit. [totient_detect](CountAgreement.lean#L134) removes the final miss at a nonunit. The remaining reading attains its upper bound, forcing every earlier positive row to have an inverse. A proper factor would then have to be the unit. [length_prime](CountLength.lean) uses cancellation of a single motion instead. The definitions of the two scans and of path length contain no primality predicate. At the unit the image is full, Ω is zero and τ, σ and φ are all one. Each test therefore fails there.

## Boundaries and next questions

The common conclusions apply to every allowed unit and, for the lattice statements, every allowed turn. The theorem constructs an origin and proves all its comparisons at that origin. It does not choose a preferred order of emergence, a preferred motion for an image, a unique ordered factor sequence or a distinguished arbitrary weight.

For the dependency question, the first open implication is whether the necessary ambient operations and laws can be obtained from the locked input without the internal counting predicate anywhere in their proof dependencies. A separate derivation replayed with that supplier disabled would establish this. The different definitions alone do not. For arithmetic functions the next comparison is whether counting pairs of individually invertible residues gives the product of the two totients for coprime moduli. The present Chinese remainder theorem supplies a correspondence of rows. A proof also has to transport the counts of rows through the correspondence. A counterexample would need a full realization of the datum, two positive coprime moduli in it, and readings whose product differs by row from the reading at the product modulus.

## What supplies the premises?

| Requirement | Supplier and scope |
| --- | --- |
| A unit and the two selected tables | [count_return](CountReturn.lean#L28) invokes the locked [polar_select](../polarization/RHPolarSelection.lean#L46) and works at every admissible unit. The input is a type, a contact relation, a positive entry and the two return conditions. |
| Arithmetic, adjoint, origin, orientation | The same solution gives the marked data by `rax_solution_iff` and `au_criterion`. The recovered group gives sums and opposites. `turn_exists` supplies a turn, with results for every turn. |
| Descent and bounded decisions | [row_count_descent](CountGaussian.lean#L19) works without separation of names. [cd_decide and cd_scan](CountPrimes.lean) use remainders and internal counting to find factors. The inverse test is decided by the gcd. |
| Product paths and scores | [factorization_exists](CountFactors.lean#L56) uses prime induction on positive counts. [hit_weight and length_weight](CountFactors.lean#L27) supply the auxiliary rules. [count_factor_laws](CountFactorLaws.lean#L55) supplies both paths in the example. |
| Simultaneous tests | [count_agreement](CountAgreement.lean#L168) obtains the two divisor readings on one scan, the inverse count and a path length, all at the same input. It compares every other admissible reading there. [count_square_laws](CountSquareLaws.lean#L42) similarly tests the same prime or the same factorization throughout. |
| Nonvanishing and boundaries | Inverses, descent, division and prime paths use the stated nonzero restrictions. The examples realize nonzero moduli, coprime and noncoprime pairs, successful and failed prime tests, and both kinds of conjugate factorization. Zero is treated separately where a power maximum or a factor path would be undefined. |
| Recovery and recording | The public theorem proves all eight groups of laws before using `hs_member_rule`. [count_model](CountModel.lean#L18) takes the existing closed solution from `polar_closed`, recovers the input by `polar_recover` and instantiates the general theorem. Only the closed witness uses the earlier construction indexed by Lean naturals. |

## Checks and remaining dependencies

The [checker](check_counts.py) uses the [shared lock](../audit/datum_lock.py). All nine mathematical imports from outside the package are local. [RHPolarSelection](../polarization/RHPolarSelection.lean) supplies the original input and solution. [RHZonalRational](../RHZonalRational.lean) supplies the denominator comparison. [RHBounds](../RHBounds.lean), [RHDescent](../RHDescent.lean) and [RHRound](../RHRound.lean) supply order, descent and rounding. [RHNorm](../RHNorm.lean), [RHGCD](../RHGCD.lean), [RHPrimeStar](../RHPrimeStar.lean) and [RHPrimeFive](../RHPrimeFive.lean) supply the lattice calculations. Their use still has to be justified by the recovered marked data. The source checks and the kernel checks cover different parts of that obligation.

The checker verifies the compiler, audit driver, prepared proof archive and matching compiled local suppliers. It applies the pinned [cycle patch](../audit/direct-cycle.patch) only to two temporary source copies. The replay rebuilds 101 modules, including all 36 number-theory files, under the shared guard with one Lean worker and a 9,536 MiB limit on both allocation and resident memory. The kernel comparison checks all three input binder domains against the locked theorem. The saved check compares the complete original selection dependency graph and the input of the return statement.

| Scope | Declarations | Theorems | Generated recursors | Declarations under Nat |
| --- | ---: | ---: | ---: | ---: |
| General result | 3,644 | 3,027 | 13 | 0 |
| Including the closed model | 6,902 | 5,472 | 58 | 134 |

These totals include the upstream proofs. The package contributes 47 definitions and 233 theorems. The general replay includes every package declaration except `count_model`. All of them are reachable from `count_return`. The closed model reaches native numbers only through `polar_closed`. Its existing field construction indexes a tower by Lean naturals.

[Directions](../Directions.lean#L1) already imports `Init`. The general proof adds no host declarations or project primitives beyond the locked selection. [The dependency report](FOUNDATIONS.md) identifies the 82 inherited host declarations, 14 project primitives, generated recursors and their use. [The inventory](../verification/number-theory/summary.json) records source fingerprints, downstream claims and checks on both proofs. [The ledger](../verification/number-theory/kernel.json.gz) gives direct dependency edges and statement records. An empty initial kernel is populated with these dependencies during replay. Lean still supplies the logic and the checker. Independent rule recovery, portable proof certificates and verification without Lean remain open under the [development standard](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md).

Run from the root of this copy with the prepared compiler and proof archive.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B number-theory/check_counts.py --inventory
python3 -B number-theory/test_counts.py
python3 -B number-theory/dependencies.py
python3 -B number-theory/check_counts.py --replay
```

The common lock passed against the recorded reference packages and its seven tests passed. All 22 package tests passed, including controls for changed inputs, extra premises, missing suppliers, extra logical dependencies, and definitions that might assume the result. The fresh replay rejected a corrupted proof of `count_return` and reproduced the saved ledger byte for byte. The saved inventory alone cannot certify changes to proof terms. Use `--record` to replace the ledger after an intentional change and a successful audit, then run `dependencies.py --write` to refresh the table and repeat the checks above.

The [reference example](../thermodynamics/check_thermal.py) was changing during verification. Its live source set and saved inventory disagreed. In particular, the saved inventory did not yet contain `thermal_accumulation`. The cross-package lock also stopped at that missing entry once the reference checklist changed. The 34 modules in its recorded version were checked in an isolated directory against the recorded source hashes, with the original checker and the same shared guard. The common lock for that snapshot and the 13 reference tests passed and the fresh kernel replay reproduced the 5,324 recorded theorem statements. This comparison covers the recorded example only. The number-theory proof uses no thermodynamics modules.
