import Concise.ConstructionValidityCore
import Concise.IncidenceCoordinates
import Concise.ProjectiveArithmetic

/-!
Truth of checked signed-coefficient formulas supplies a nonzero coordinate at
every node of the exact incidence syntax. This proves the existing recursive
geometric validity predicate without any prior recipe-validity premise.

The interpretation still uses the complex field, homogeneous coordinates and
the calibrated projective frame. Arbitrary finite representatives retain the
existing number-line condition p₀ ≠ 0 and p₂ = 0. No ball-closure or elimination
of the scalar/module substrate is asserted.
-/
noncomputable section
namespace Concise.ConstructionValiditySemantics

open IncidenceCertificateCore IncidenceCoordinates

/-- Each selected target is a unit in the explicit complex interpretation. -/
theorem unit_value_ne_zero (x y : ℂ) (w : ConstructionValidityCore.UnitWitness) :
    value x y (ConstructionValidityCore.unitPolynomial w) ≠ 0 := by
  cases w <;> simp [ConstructionValidityCore.unitPolynomial, value_one, value_sub, value_zero]

/-- A zero interpreted triple has zero at every selectable coordinate. -/
theorem coordinate_zero_of_vector_zero (x y : ℂ) (w : ConstructionValidityCore.UnitWitness)
    (v : Triple SignedPolynomial) (h : vectorValue x y v = 0) :
    value x y (ConstructionValidityCore.coordinate w v) = 0 := by
  cases w <;> first
  | simpa [ConstructionValidityCore.coordinate, vectorValue] using congrFun h (0 : Fin 3)
  | simpa [ConstructionValidityCore.coordinate, vectorValue] using congrFun h (1 : Fin 3)
  | simpa [ConstructionValidityCore.coordinate, vectorValue] using congrFun h (2 : Fin 3)

/-- Formula truth proves nonzeroness of this actual node evaluation. -/
theorem node_nonzero_of_formula (x y : ℂ) {k : Kind} (e : Construction k)
    (h : CubicCheckerCore.Holds (ConstructionValidityCore.nodeFormula e)) :
    ProjectiveArithmetic.Construction.eval (ProjectiveArithmetic.coordinates x y) (geometryConstruction e) ≠ 0 := by
  intro hz
  have hv := value_of_balanced x y _ _
    (ConstructionValidityCore.node_of_formula KernelFromCore.complexInterpretation x y e h)
  have hzv : vectorValue x y (eval symbolicFrame e) = 0 :=
    (construction_meaning x y e).trans hz
  exact unit_value_ne_zero x y (ConstructionValidityCore.witness e)
    (hv.symm.trans (coordinate_zero_of_vector_zero x y (ConstructionValidityCore.witness e) _ hzv))

/-- The recursive certificate covers leaves and every join and meet result. -/
theorem valid_of_all_nodes (x y : ℂ) {k : Kind} (e : Construction k)
    (h : ConstructionValidityCore.AllNodes (fun {_} e => CubicCheckerCore.Holds (ConstructionValidityCore.nodeFormula e)) e) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) (geometryConstruction e) := by
  induction e with
  | atom a => exact node_nonzero_of_formula x y (.atom a) h
  | join p q hp hq =>
    exact ⟨hp h.1, hq h.2.1, node_nonzero_of_formula x y (.join p q) h.2.2⟩
  | meet p q hp hq =>
    exact ⟨hp h.1, hq h.2.1, node_nonzero_of_formula x y (.meet p q) h.2.2⟩

/-- Generic formula-truth boundary for the unchanged geometric validity type. -/
theorem valid_of_formula (x y : ℂ) {k : Kind} (e : Construction k)
    (h : CubicCheckerCore.Holds (ConstructionValidityCore.formula e)) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) (geometryConstruction e) :=
  valid_of_all_nodes x y e ((ConstructionValidityCore.formula_meaning e).mp h)

theorem valid_of_accepted (x y : ℂ) {k : Kind} (e : Construction k)
    (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate (ConstructionValidityCore.formula e) = true) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) (geometryConstruction e) :=
  valid_of_formula x y e (CubicCheckerCore.check_sound _ _ h)

/-- These four endpoints refer to the literal pre-existing construction ASTs. -/
theorem addition_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds ConstructionValidityCore.additionFormula) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.addConstruction :=
  valid_of_formula x y addConstruction h

theorem negation_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds ConstructionValidityCore.negationFormula) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.negConstruction :=
  valid_of_formula x y negConstruction h

theorem subtraction_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds ConstructionValidityCore.subtractionFormula) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.subConstruction :=
  valid_of_formula x y subConstruction h

theorem multiplication_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds ConstructionValidityCore.multiplicationFormula) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.mulConstruction :=
  valid_of_formula x y mulConstruction h

theorem addition_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate ConstructionValidityCore.additionFormula = true) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.addConstruction :=
  addition_of_formula x y (CubicCheckerCore.check_sound _ _ h)

theorem negation_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate ConstructionValidityCore.negationFormula = true) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.negConstruction :=
  negation_of_formula x y (CubicCheckerCore.check_sound _ _ h)

theorem subtraction_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate ConstructionValidityCore.subtractionFormula = true) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.subConstruction :=
  subtraction_of_formula x y (CubicCheckerCore.check_sound _ _ h)

theorem multiplication_of_accepted (x y : ℂ) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate ConstructionValidityCore.multiplicationFormula = true) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.mulConstruction :=
  multiplication_of_formula x y (CubicCheckerCore.check_sound _ _ h)

theorem addition_certified (x y : ℂ) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.addConstruction :=
  addition_of_accepted x y ConstructionValidityCore.additionCertificate ConstructionValidityCore.addition_accepted

theorem negation_certified (x y : ℂ) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.negConstruction :=
  negation_of_accepted x y ConstructionValidityCore.negationCertificate ConstructionValidityCore.negation_accepted

theorem subtraction_certified (x y : ℂ) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.subConstruction :=
  subtraction_of_accepted x y ConstructionValidityCore.subtractionCertificate ConstructionValidityCore.subtraction_accepted

theorem multiplication_certified (x y : ℂ) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.coordinates x y) ProjectiveArithmetic.mulConstruction :=
  multiplication_of_accepted x y ConstructionValidityCore.multiplicationCertificate ConstructionValidityCore.multiplication_accepted

/-- No canonical representative is assumed: every finite number-line scale is
transported by the existing general representative-equivalence theorem. -/
theorem valid_representatives_of_formula (p q : ProjectiveArithmetic.Number) {k : Kind}
    (e : Construction k) (h : CubicCheckerCore.Holds (ConstructionValidityCore.formula e)) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.frame p.val q.val) (geometryConstruction e) :=
  ProjectiveArithmetic.valid_representatives p q _ (valid_of_formula (ProjectiveArithmetic.readout p) (ProjectiveArithmetic.readout q) e h)

theorem valid_representatives_of_accepted (p q : ProjectiveArithmetic.Number) {k : Kind}
    (e : Construction k) (certificate : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check certificate (ConstructionValidityCore.formula e) = true) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.frame p.val q.val) (geometryConstruction e) :=
  valid_representatives_of_formula p q e (CubicCheckerCore.check_sound _ _ h)

theorem addition_representatives (p q : ProjectiveArithmetic.Number) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.frame p.val q.val) ProjectiveArithmetic.addConstruction :=
  ProjectiveArithmetic.valid_representatives p q _ (addition_certified _ _)

theorem negation_representatives (p : ProjectiveArithmetic.Number) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.frame p.val p.val) ProjectiveArithmetic.negConstruction :=
  ProjectiveArithmetic.valid_representatives p p _ (negation_certified _ _)

theorem subtraction_representatives (p q : ProjectiveArithmetic.Number) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.frame p.val q.val) ProjectiveArithmetic.subConstruction :=
  ProjectiveArithmetic.valid_representatives p q _ (subtraction_certified _ _)

theorem multiplication_representatives (p q : ProjectiveArithmetic.Number) :
    ProjectiveArithmetic.Construction.Valid (ProjectiveArithmetic.frame p.val q.val) ProjectiveArithmetic.mulConstruction :=
  ProjectiveArithmetic.valid_representatives p q _ (multiplication_certified _ _)

end Concise.ConstructionValiditySemantics
