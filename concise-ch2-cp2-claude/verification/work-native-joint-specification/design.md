# One numeric joint Specification: private design and executable boundary

The prototype gives one closed formula for the original guarded unique whole
output. It does not replace that formula with an atom named `Specification`, a
truth field, or a pair of previously checked certificate numbers. The current
implementation proves exact syntax recovery and well-formedness only. A generic
proof checker, its semantic soundness, the exact source-equivalence theorem, and
a checked proof of this sentence remain to be implemented.

## Existing source obligation

`Drk/Papers/NoFreeParameters/ReproductiveSpecificationSymmetry.lean` defines
`Specification s y` by admission of `s` and one companion `μ`. The same `μ`
determines orthogonality/determinant, the matrix `Q`, the whole returned kernel,
the output state's kernel, phase and direction, and every indexed output section
for every finite presentation of its input section. `Q` is exactly
`pairBlock + trace(pairBlock) • 1`; both diagonal trace additions are retained.

`NativeSpecificationAssembly.exists_unique_of_accepted` proves this externally
from generic accepted companion and finite-expansion certificates. That theorem
is useful evidence of the mathematical decomposition. It is not itself an
internal code for the joint statement and must not become a checker opcode.

The first joint sentence concerns this complete `Specification` relation and
its guarded unique whole output. The later `recursive_specification` package's
additional nonemptiness, predecessor and recursive-renewal statements are
separate obligations; they are not silently included in this first sentence.

## Generic data language

`NativeJointSyntax.lean` imports only `Init`. Its type grammar is:

```lean
Ty := scalar | boolean | index | prod Ty Ty | arrow Ty Ty | list Ty
```

The raw term grammar has de Bruijn variables; construction-only named free
variables; scalar zero, one, negation, addition, multiplication, inversion and
star; Boolean literals; products and projections; lambda/application; list
nil/cons/map; a scalar list-sum binder; and generic Boolean conditionals.
Free construction variables are rejected by `infer`; the final formula is closed.
The abstraction builders lift escaping bound indices and increment depth under
lambda, map, sum and formula binders. There are no geometric primitive atoms.

Formula constructors are truth, falsity, typed equality, conjunction,
implication, universal and existential quantification. Equality applies to
functions and complete products as well as scalars. `infer` and `wellFormed`
check the syntax's types; neither claims a proof or mathematical truth.

The abbreviations are ordinary expanded syntax:

```text
Point   = Scalar × Scalar
Row     = Scalar × Point             -- coefficient first
Section = Point → Scalar
Kernel  = Point → Section
State   = Kernel × (Scalar × (Point × (Index → Section)))
Output  = Kernel × State
```

`Index` is an arbitrary type supplied by the external semantic model, not a
finite numeric enumeration and not an internally derived universe.

## Literal closed sentence

For every Boolean face and raw state `s`, the sentence is:

```text
Generated(face,s) ∧ Admitted(face,s) →
  ∃ y : Output,
    Relation(face,s,y) ∧
    ∀ y' : Output, Relation(face,s,y') → y' = y
```

`Generated(face,s)` is literally:

```text
∀ i : Index, ∃ rows : List Row,
  content(s,i) = λ z. sum rows (λ r. coefficient(r) * kernel(face,z,label(r)))
```

This replaces the source state's implicit section-span subtype with an
explicit formula. It does not assume that every arbitrary function is generated.
`Admitted` expands the entire input-kernel function equality, the phase equation
`star phase * phase = 1`, and the two-coordinate unit-direction equation. The
phase-norm and norm-square equivalences are semantic obligations over the
already-given complex field.

`Relation` says that the output state is generated, that the input is admitted,
and that there exists one `μ : Point` satisfying both companion equations and
all output fields. Its final clause is literally:

```text
∀ i : Index, ∀ rows : List Row,
  content(s,i) = rowsSection(face,rows) →
  content(outputState(y),i) = movedRowsSection(face,Q(direction(s),μ),rows)
```

Rows can be empty, have duplicates or zero coefficients, or yield colliding
moved labels. No selected or canonical presentation is substituted for this
universal quantifier. The source and target kernels are whole functions, not
sampled coordinate values. Both kernel faces use the actual cubic and
inverse-cubic expressions; inversion is total, so no new singularity exclusion
is added.

## Exact numeric representation now implemented

`NativeJointCodecs.lean` represents every type, term and formula constructor
and every payload in an explicitly tagged finite tree. It reuses the existing
bounded token-to-natural-number infrastructure through five physically copied
Init-only dependency modules. Separate outer tags distinguish types, terms and
formulas. Arbitrary natural indices, nested functions, lists and binders are
retained. Unconditional decoder/encoder roundtrips and encoder injectivity are
proved for all three syntactic categories.

`sentenceCode : Nat` encodes the entire closed formula. Theorems recover exactly
`sentence` from that code and show `wellFormedCode sentenceCode = true`.
`wellFormedCode` deliberately has no proof-code argument: it checks formation,
not truth. No numeric proof or generic semantic soundness is claimed by this
prototype.

## Proposed minimal generic proof interface

The next module should implement a bidirectional, structurally recursive
checker with the interface:

```lean
check (types : List Ty) (hypotheses : List Formula)
    (proof : Proof) (conclusion : Formula) : Bool
```

`Proof` must be a finite raw syntax object, with no Lean `Prop` fields, theorem
names, target-formula equality tests or source-specific rule constructors.
All rules first enforce formation in the current type context. A minimal rule
set sufficient for this obligation is:

- Assumption lookup; truth introduction; falsity elimination; conjunction
  introduction/elimination; implication introduction/elimination.
- Universal introduction/elimination and existential introduction/elimination.
  Extending the type context lifts all existing hypotheses. Elimination of an
  existential uses a fresh bound witness and a lifted conclusion; it cannot
  permit that witness to escape. Substitution must be capture-avoiding under
  every binder, including map and sum.
- Equality reflexivity, symmetry, transitivity and substitution in a typed
  formula motive. Product and function extensionality are generic rules, with
  their model-level justification explicit. Lambda beta/eta and product/list
  computation use checked syntactic conversions or finite rewrite traces.
- Generic Boolean case splitting for an arbitrary Boolean term, and generic
  list constructors/elimination. A generic sum-congruence rule checks the
  elementwise scalar equality under a new row binder. Generic sum-map and
  empty/cons reductions suffice for arbitrary finite lists.
- Scalar reflection leaves use the already sound generic equality/ideal
  checker on explicit scalar subterms. A finite atom table maps abstract scalar
  variables to well-typed terms. Reification must verify the exact displayed
  scalar equations, hypotheses and inverse guards after substitution. It must
  not accept a theorem name, a claimed truth field, or an unrelated atom table.

This is a design contract, not a list of implemented inference rules. A generic
natural-deduction derivability relation alone is also insufficient: acceptance
must be a computation on a finite proof object, followed by a proved soundness
theorem. A proof of the soundness theorem in Lean remains external metatheory.

## Model and source-equivalence obligations

The semantic model will interpret scalar as `ℂ`, Boolean as `Bool`, `index` as
an arbitrary `Index`, products/functions/lists as the full corresponding Lean
types, and `sum` as the finite fold of scalar values. An intrinsically typed
elaborated AST and typed environments are preferred: `Index` may be empty,
so no `Inhabited Index` or arbitrary semantic default is allowed. For
`Index : Type u`, scalar and Boolean carriers can be lifted with `ULift` to
the common semantic universe; this does not restrict the index type.
Lambda/application must
range over actual functions, not numeric function names. The proposed Lean-facing elaboration interface is:

```lean
-- Internal checked syntax, separate from the serialized raw Term.
Var : List Ty → Ty → Type
TypedTerm : List Ty → Ty → Type
-- For example:
-- lam : TypedTerm (a :: Γ) b → TypedTerm Γ (.arrow a b)
-- sum : TypedTerm Γ (.list a) → TypedTerm (a :: Γ) .scalar →
--       TypedTerm Γ .scalar
elaborate : (Γ : List Ty) → Term → Option (Σ τ, TypedTerm Γ τ)
```

The typed environment supplies a value only for each actual typed variable;
empty contexts or empty index carriers require no default. The evaluator then
recurses on checked syntax. Formation must be related to successful elaboration
by an explicit theorem; the current Boolean `wellFormed` is not already that
theorem. The required generic checker theorem is:

```text
check Γ Δ p φ = true →
  for every typed valuation ρ, all hypotheses Δ hold at ρ → φ holds at ρ
```

That theorem must not use the old Specification existence/uniqueness theorem,
old companion laws, or old transport/expansion laws to prove an accepted target.
Function extensionality, the complex field, lists, logical inference and Lean's
kernel remain explicit foundations. No claim of a ZFC, Mathlib or general
axiom elimination follows from an empty-axiom executable core.

The root-owned `rows/NativeSectionRows.lean` supplies the exact bridge needed
for explicit generation: `pairSumWith_eq_linearCombination`, coefficient
surjectivity, `pairGenerated_iff_mem`, individual representation equivalence,
and `all_pair_rows_iff_all_expansions`. The same coefficients are used with
arbitrary label families, so moved-label collisions are retained.

The joint semantic bridge must additionally prove the point-pair/Fin-2
bijection, exact kernel and `Q` interpretations, admission equivalence, raw-state
versus typed-state correspondence, and both directions of the entire relation
and unique-output sentence. The output's explicit Generated predicate is
necessary for the reverse conversion to the source subtype.

## Intended checked derivation

After the generic rules and soundness are proved, expand the accepted companion
certificate into ordinary scalar equality deductions and existential reasoning.
Use a concrete shared witness `μ`; construct the whole output by products and
lambda terms. Its content witness is the adjoint pullback `λ i z. content(s,i)
(Qᴴ z)`. Generic adjoint-kernel scalar equalities, sum congruence and the input
Generated witnesses establish every output presentation and its generation.
For uniqueness, two candidate outputs have the same companion by scalar ideal
reasoning; their kernel, phase and direction fields then agree. For each index,
use an input Generated witness to identify both entire output sections, and
apply generic function/product extensionality.

The resulting finite proof must be checked against `sentence` itself. Only
then should a numeric proof codec and actual stored-packet membership bridge
be added. The external assembly theorem may validate the intended meaning, but
must not stand in for this checked derivation.
