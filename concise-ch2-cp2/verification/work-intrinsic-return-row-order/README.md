# Order and measurement from contact rows

The [input](prior/ReturnRowInput.lean#L8) is unchanged. The new [joint theorem](ReturnOrderReturn.lean#L42) holds on a single set of marks. Its only proof premise is `Concise.ContactInput.rows Q`. This package adds 200 theorems and 11 definitions in 25 modules to a separate branch of the proof development. It does not change the review manuscript.

## What the input supplies

For names x and y, row agreement means that x and y contact exactly the same names. A direction is determined by row agreement or lack of a common contact. The input requires one simultaneous system of witnesses on a symmetric binary relation.

1. A total, onto shift carries agreement on each nonblank direction forward and takes o to e. A turn preserves and reflects contacts, takes f to e, and the row of f misses the direction of e.
2. Every shift step passes the specified alternative involving contacts in the two directions and transport to the first direction.
3. One paired motion has different forward and inverse-partner readings at e.
4. For every row of the first direction apart from the row of o, two steps of one motion reach that row from e. The motion fits the specified square with the turn, has the required conditional period, and satisfies the common endpoint condition with the paired motion in step 3.

These requirements encode substantive geometry. In particular, the double step supplies [square roots](ReturnOrderRoots.lean). The input contains no arithmetic, equality of names, or field symbol. The proofs still use Lean's type theory. All equalities of scalar values in the conclusions refer to entire rows unless the statement explicitly says otherwise.

## How order arises

Given a row witness, [each scalar](ReturnOrderParts.lean#L205) has unique fixed components u and v in the expression u + iv, relative to a chosen quarter turn i with i² = −1. Their readings satisfy 2u = x + x* and i(2v) = x − x*. The involution has i* = −i. The adjoint fixes the real component and negates the imaginary component.

* The square root of a self-adjoint scalar is fixed or skew. Thus either the scalar or its negative is a square of a fixed scalar.
* [Addition of squares](ReturnOrderNorm.lean) uses (x + iy)(x − iy) = x² + y² for fixed x,y. Every norm is a square of a fixed scalar, by taking a square root before taking its norm.
* [Anisotropy](ReturnOrderCone.lean) excludes a zero sum of two such squares unless both vanish. Hence the square of a nonzero fixed scalar is strictly positive.

The [resulting order](ReturnOrderField.lean#L81) is total and dense on the self-adjoint part. Each nonnegative scalar there has a unique nonnegative square root. The [uniqueness proof](ReturnOrderUnique.lean#L49) compares with every candidate positive cone deciding signs on nonzero fixed rows, excluding zero and closed under addition and multiplication. The candidates are quantified in the conclusion. The same test cannot make every nonzero square in the full scalar field positive, since 1 + i² = 0.

## Counting, exponentiation and truth values

[Counting rows](ReturnOrderCount.lean#L39) are the least collection containing the zero row and closed under adding the unit. [Successor](ReturnOrderCounting.lean) is strictly increasing and never gives zero. The generated order has no intermediate counting row between a row and its successor. Induction and recursion for the two operations use relations and respect all names. The separate [Nat comparison](ReturnOrderNumerals.lean#L215) proves characteristic zero by matching exactly these rows to the ordinary natural numbers, preserving and reflecting addition, multiplication, equality and strict order. The comparison is excluded from the direct proofs.

[Powers](ReturnOrderPower.lean#L234) start at the unit and multiply once per successor. Their domain is exactly an axial base and a counting exponent. This includes the convention that the zeroth power of zero is one. The laws for addition and multiplication of exponents and the power of a product are proved for these operations.

[Truth readings](ReturnOrderLogic.lean#L63) on both tables agree exactly with idempotents of this multiplication. They implement conjunction by xy, disjunction by x + y − xy and negation by 1 − x. A proposition Z has a simultaneous reading if and only if Z ∨ ¬Z. This is distinct from a verified record of Z, which requires Z. Neither encoding proves an arbitrary proposition.

## One unit, two domains

The [unit test](ReturnOrderMark.lean) reads the diagonal at a blank row of either decoded contact relation. Even two different solution witnesses sharing a single table must agree on the unit as a row, including when the witnesses use opposite faces of the shared table. This is an algebraic unit relative to the table. It does not specify a dimensional length in external units.

[The comparison theorem](ReturnOrderMeasure.lean) gives the Cauchy–Schwarz inequality with equality exactly at alignment, also for zero vectors. Projective quadrance and the complementary projection fraction of two nonzero directions take exactly the pairs of nonnegative fixed scalars summing to one. The converse explicitly realizes every such pair by a unit row.

Write h for the recovered pairing. [The ball theorem](ReturnOrderBall.lean#L184) characterizes h(x,x) < 1 as the greatest subset closed under multiplication by fixed scalars between zero and one and containing no pair with h(x,y) = 1. Cauchy–Schwarz excludes such a pair inside. Outside, take y = x/h(x,x). This contraction has h(x,y) = 1. Thus one radial test finds a pole for every excluded point. Inside, both response values are nonzero and the reciprocal uses an actual two-sided inverse. This construction works on the full affine input to select an interior. Restricting the starting contact table to the interior would erase the pole information.

## How much return forces about the exponent

The [exponent experiment](ReturnOrderExponent.lean) uses every positive counting row a in the formulas (1 + h)ᵃ and the reciprocal of (1 − h)ᵃ with value zero at the pole. These tables have all of the following properties at once.

* Every pair has a value, unique up to row agreement.
* Both decoded contact relations agree with those of the cubic pair. The same marked orientation returns the original contact relation.
* [Decoding and evaluating again](ReturnOrderReplay.lean) with the same marks and exponent reproduces both tables at every triple of names.
* [The compact reading at the unit](ReturnOrderCalibration.lean) is 2ᵃ. Distinct exponents are distinguished there. The reading is the product of three copies of the recovered double exactly when a is the third count. That one reading is equivalent to pointwise agreement with both cubic formulas.

The construction holds the exponent fixed during reevaluation. It does not derive a rule that selects this exponent before evaluation. In particular, the use of 2 × 2 × 2 in the calibration theorem is a test in its conclusion. The [closed example](ReturnOrderModels.lean) exhibits an actual instance with nonzero interior, both original links and a different compact reading at exponent one.

## Exact scope

The positive results do not yet derive the simultaneous input from a bare prescription to preserve old relationships while adding new ones. The known order and quadratic decomposition do not establish Archimedeanness, analytic completeness or identification with the usual complex numbers. No classification by four geometric families is invoked. Deriving the cubic calibration from the conjunction of additional nonzero comparisons remains open.

The complete [inventory](Inventory.md) and [proof index](proof-index.tsv) distinguish the scopes of the theorems. The [premise table](premises.tsv) classifies outer proof arguments and includes the theorem types. Stronger statements outside a dependency graph are not consequences of replaying that graph.

## Evidence

The [kernel log](independent.log) and the two reduced checkers report an initially empty Lean environment at trust level zero. The dependency graphs contain no axioms, quotient primitives, unsafe or partial declarations, Mathlib, `propext`, `Quot.sound`, `Classical.choice` or `sorryAx`. Each checker also rejects a deliberately corrupted theorem. The [input mutation test](mutation.log) detects removal of the conditional period clause. It tests fidelity of the formula and does not prove independence of that clause.

| Checked scope | Submitted declarations | Theorems | Kernel-generated recursors |
|---|---:|---:|---:|
| [Order from rows](Order.zip) | 531 | 412 | 8 |
| [Direct recovery and return](Recovery.zip) | 771 | 618 | 9 |
| [Cumulative tower](audit.json.gz) | 13,353 | 10,496 | 107 |

The two smaller graphs use neither Nat nor Bool. The cumulative count includes all 13,140 previously checked declarations, 211 new named declarations and two auxiliary definitions generated for pattern matching. Of the 10,496 theorem types, 9,238 have at least one outer proof argument, and 124 have no outer binders. Among the 618 direct theorems the respective counts are 599 and zero. These are syntactic counts. Most such arguments are the local hypotheses of implications. [The premise checker](premises.py) separately verifies the exact premise lists for the public results. [Existence](ReturnOrderModels.lean) is unconditional and uses the older concrete model. It does not imply the instance condition for an arbitrary relation.

The kernel verified proof records at arbitrary finite depth under `au_solution` and the paired records of the earlier `rf_solution` under their respective hypotheses for all 10,496 theorems. This is a check that proved implications can be recorded without changing their content. It supplies neither excluded middle nor the rules of the checking kernel.

The [historical ledger](historical.tsv) tracks 7,343 older declarations. [2,435 comparisons](signature-check.tsv) remain open, including 2,280 whose historical statement types depend on axioms, 153 generated propositional equalities and two statements involving completeness. The [historical audit](history/type-audit.tsv) lies outside the direct proof graph. No unresolved name has been promoted on the strength of a nearby theorem.

## Rechecking

In a trusted unpacked archive use Python 3 and the exact Lean build specified in [compiler.txt](compiler.txt). The following checks run without upstream project modules.

```sh
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
```

The [source rebuild](fresh-build.log) uses `python3 -B replay.py` on the original machine. It rebuilds all 25 local modules in a temporary directory against the upstream objects listed by [lean_path.txt](lean_path.txt), then compares the full graph, replay program and results. The historical source audit requires its own historical build. The independent kernel check uses only the stored proof terms.
