# The common generated part of two return geometries

[Input](prior/ReturnSingleInput.lean#L8) · [Scalar theorem](ReturnCorDatum.lean#L53) · [Return on the original labels](ReturnIntersectionOriginal.lean#L133) · [Comparison on those labels](ReturnCorOriginal.lean#L90) · [Dependency counts](scopes.md) · [Small independent check](Scalar.zip)

Two arbitrary instances of the same formal datum have a common generated geometry. Its generated self-adjoint scalars have exactly one arithmetic correspondence. On adjoining a skew unit there are exactly two arithmetic correspondences preserving the adjoint, distinguished by the sign of its image. Both carry the two signed comparison tables.

This is a separate successor to the induced development. It keeps the standalone input unchanged. All 239 new declarations have a joint dependency closure free of field-model code. The original-label comparison now uses just two instances of the input. It needs no third reference plane, supplied correspondence or assumption that an ambient plane is generated.

## What the result assumes

The [input](prior/ReturnSingleInput.lean#L8) is one proposition on a binary relation. It quantifies over points, relations, aligned positions, motions, paired actions, a shift, a turn and exact reproduction. A witness asserts the simultaneous geometric conditions written there. The expression contains logical quantifiers, equality and other core logical operations. Its chart operations, scalars, signs, dimensions, measurements and signed tables are absent as parameters.

The comparison has three distinct scopes.

| Scope | Conclusion | Boundary |
|---|---|---|
| [Generated self-adjoint scalars](ReturnCorDatum.lean#L65) | A unique pointwise match preserving and reflecting addition, multiplication, order and incidence, including the unit and origin | The generated values are the closure of zero and one under the field operations and nonnegative square roots. |
| [Generated scalar axes](ReturnCorDual.lean#L77) | Exactly two pointwise matches preserving the arithmetic tables and the adjoint. The corresponding grid relations preserve and reflect incidence and carry both signed tables. | This counts relations satisfying [the stated axis conditions](ReturnCorPlaneAxis.lean). Additional relabellings and general point motions are outside that count. |
| [Generated restrictions on the original labels](ReturnCorOriginal.lean#L90) | Each restriction satisfies the input. A single relation total in both directions compares the two compact incidences and carries both signed tables on the retained labels. | The input incidence may have either polarity. The bridge is between the compact faces. Several labels can represent one row. |

## How the comparison is constructed

1. [Recover a chart](ReturnCorChart.lean#L58) from the simultaneous contact restrictions. The paired motions supply commutation, and the transverse tests give square roots. The low-level lemmas that use a chart or roots receive them here.
2. Start at both origins and [take the unit step together](ReturnCorMarks.lean#L51). The step is expressed by closure under the two geometric additions. [Order of marks](ReturnCorMarks.lean#L94) follows by removing matching steps. [Signed differences](ReturnCorSeed.lean#L73) form an initial partial comparison with the same signs. The terms of this argument contain neither `Nat` nor `Bool`.
3. A [partial comparison](ReturnCorBase.lean#L48) contains the two distinguished pairs, is closed under addition, opposite and product, and agrees on the square-value test. Coverage is not required. [Inversion](ReturnCorFracInverse.lean#L49) extends the comparison by clearing positive denominators. For a nonzero value \(a\), use \(a^2\) as the denominator of its inverse and \(a\) as the numerator.
4. [Adjoin two nonnegative roots](ReturnCorExtension.lean#L52) by pairing expressions \(a+b r\) with paired coefficients and \(r^2=d\). For opposite signs the decisive comparison is [between the squares](ReturnCorSigns.lean#L50) \(a^2\) and \(b^2 d\), already paired. This includes the cases of zero and a root already available.
5. [A compatible pair](ReturnCorStable.lean#L53) can be added to every partial comparison by extending it while retaining all earlier pairs. Two such pairs can therefore be used together. [Induction on construction](ReturnCorImage.lean#L52) supplies partners for every generated scalar. For those inputs, [a single partial witness](ReturnCorMatch.lean#L60) already forces the same answer. [Uniqueness](ReturnCorUnique.lean#L75) follows for any comparison of the two operation tables.

## Restriction and return

On the point type, form the intersection of predicates containing the unit and closed under addition, negation, multiplication, inversion where defined, all square roots and grid formation. This defines the generated part. It does not assert that the whole ambient state is generated.

The [coordinate proof](ReturnCorPlaneCoordinates.lean#L111) identifies precisely these points in either choice of phase. Its [fixed-axis part](ReturnCorPlaneCoordinates.lean#L115) recovers the scalar construction above. [Internal changes of axes](ReturnIntersectionMotion.lean#L90) give enough motion on the intersection to reconstruct its own [arithmetic and return law](ReturnIntersectionDatum.lean#L95). [The signed outputs](ReturnIntersectionOutput.lean#L117) and all defined projective quadrances and spreads on retained points stay inside. [A second generation](ReturnIntersectionSolution.lean#L107) covers the whole restricted chart at its induced marks. [Pullback to the original names](ReturnIntersectionOriginal.lean#L133) recovers the input for each of the two link relations and for the restricted original incidence.

This is an idempotence theorem for the specified closure. The earlier `idc_nested` and `idc_strict` in the [proof index](proof-index.tsv) give an ambient solution containing a proper generated solution. A finite incidence test distinguishes them. The result here cannot identify every full solution or select the complete analytic complex numbers. Nor does it derive every condition of the contact input from bare symmetry preservation.

The [exterior calculation](Exterior.md) derives the pole from the volume pairing, gives its norm as a Gram determinant and derives polar-line spread on its exact nondegenerate domain.

## Audit and remaining scope

| Independently submitted terms | Declarations | Theorem proofs | Additional kernel recursors |
|---|---:|---:|---:|
| [Scalar comparison from the literal input](first-kernel.log) | 1,833 | 1,460 | 26 |
| [Combined direct proofs excluding field models](direct-kernel.log) | 8,855 | 6,948 | 83 |
| [Entire cumulative graph](independent.log) | 12,063 | 9,373 | 106 |

Each run constructed a new empty kernel environment at trust level zero, checked the standalone input against its stored body, and rejected a deliberately corrupted proof. These scopes overlap. The two smaller runs used separate proof data extracted by following constants from their own roots. [The full graph](audit.json.gz) retains types and immediate dependencies. The [scope report](scopes.md) lists the exact transitive counts and the [local inventory](inventory.md) shows every new theorem type and definition signature. The 45 local modules contribute 212 named theorems and 27 definitions. Another [22 earlier supporting theorems](extra.tsv) entered the cumulative dependency closure. All 9,139 earlier theorem proofs were retained.

* The scalar result excludes `Nat`, `Bool`, the signed tables, the recording construction, the concrete field construction and its field interface. The whole direct layer still uses Lean natural numbers for parts of the earlier growth and recovery arguments and Booleans for sign choices. The [three verification scopes](scopes.md) distinguish proof dependencies from the larger import environment used to elaborate the source files.
* The cumulative graph also includes the independently constructed existence example, the strict extension, and older proofs that go through a concrete field. It rejects axiom declarations including `propext`, `Classical.choice` and `Quot.sound`, quotient primitives, unsafe and partial declarations, placeholders and Mathlib. No ZFC axiom system is imported. The proof terms remain relative to Lean’s logical rules and their implementation.
* The cumulative replay separately checks paired recording of every theorem at arbitrary depths under a solution. The rule `sgl_membership` identifies universal recording on a fixed input relation with implication from the datum. Recording a conditional theorem preserves its hypotheses. This supplies no proof of those hypotheses and no internal justification of the kernel.
* [The historical screening](signature-check.tsv) continues to flag 2,435 of 7,343 older entries. The screening compares printed signatures. Related relational results in this package do not certify the original real, complex or Mathlib statements.

## Rechecking

For the smallest verification, extract [Scalar.zip](Scalar.zip) and follow [the scalar instructions](Scalar.md). Its checker uses the stock Lean implementation library to read the terms. The raw proof terms run through an independently created kernel. For native proof data use a trusted copy and the exact [Lean build](compiler.txt).

In this full package, the following commands check the evidence, replay the entire graph from the saved terms with no upstream project files, then independently extract and replay the two smaller graphs.

```sh
ulimit -s 65520
lean prior/ReturnSingleInput.lean
python3 -B check.py
python3 -B isolated.py
python3 -B layers.py
```

Use `--lean /absolute/path/to/lean` on the last two commands to select a specific compiler. The [isolated checker](kernel-check.txt) and [subset checkers](layers.py) run in temporary directories with the project paths removed. The saved source compilation [log](fresh-build.log) comes from rebuilding all 45 new modules.

To re-elaborate those sources, the working copy also needs the upstream artifacts in [lean_path.txt](lean_path.txt). Running `python3 -B replay.py` there rebuilds the local modules in a fresh directory and compares the new graph and log against the saved versions. The independent term checks work without those upstream artifacts.
