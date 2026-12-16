import SignedExactLogic
import SignedPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q M D P : X → X → Prop} {e o f x y : X} {K L : X → X → X → Prop}

/-- A reading on one fixed face exists for every proposition precisely
    under excluded middle. The witness may depend on the proposition. -/
theorem hs_exact_truth_total (s : rax_solution Q e K L) :
    (∀ Z : Prop, ∃ x, ReadsBit K Z x) ↔ ∀ Z : Prop, Z ∨ ¬ Z := by
  have pair := rax_solution_iff.mp s
  constructor
  · intro all Z
    obtain ⟨x,r⟩ := all Z
    exact (rbit_limit pair).mp ⟨x,r,(rbit_agree pair).mp r⟩
  intro casesP Z
  obtain ⟨x,r,_⟩ := (rbit_limit pair).mpr (casesP Z)
  exact ⟨x,r⟩

/-- Requiring the unit test at the reading to be literally the
    input proposition adds exactly propositional extensionality.
    No choice function on propositions occurs in either direction. -/
theorem hs_exact_truth_literal (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    (∀ Z : Prop, ∃ x, ReadsBit K Z x ∧ Z = AtUnit K x) ↔
      (∀ Z : Prop, Z ∨ ¬ Z) ∧ (∀ Z W : Prop, (Z ↔ W) → Z = W) := by
  constructor
  · intro h
    refine ⟨(hs_exact_truth_total s).mp (fun Z => ?_),?_⟩
    · obtain ⟨x,r,_⟩ := h Z
      exact ⟨x,r⟩
    intro Z W eq
    obtain ⟨x,r,zx⟩ := h Z
    obtain ⟨y,t,wy⟩ := h W
    obtain ⟨_,_,_,compare⟩ := hs_exact_logic_points s pin
    have other : ReadsBit L W y := (rbit_agree (rax_solution_iff.mp s)).mp t
    have xy := (compare Z W x y r other).mp eq
    exact zx.trans ((congrArg (AtUnit K) xy).trans wy.symm)
  rintro ⟨casesP,same⟩ Z
  obtain ⟨x,r⟩ := (hs_exact_truth_total s).mpr casesP Z
  exact ⟨x,r,same Z (AtUnit K x) r.2⟩

/-- The reading comparison for the two sides of the historical
    function test has exactly the strength of dependent function
    extensionality on small types. -/
theorem hs_exact_truth_sections (s : rax_solution Q e K L) :
    (∀ (A : Type) (B : A → Type) (f g : ∀ a, B a) x,
      ReadsBit K (f = g) x ↔ ReadsBit L (∀ a, f a = g a) x) ↔
    ∀ (A : Type) (B : A → Type) (f g : ∀ a, B a), (∀ a, f a = g a) → f = g := by
  constructor
  · intro h A B f g
    exact ((hs_exact_profile s (f = g) (∀ a, f a = g a)).mpr (h A B f g)).mpr
  intro same A B f g
  exact (hs_exact_profile s (f = g) (∀ a, f a = g a)).mp
    ⟨fun eq a => congrFun eq a,same A B f g⟩

/-- The division graph has a single point as output, including at
    the zero denominator. Solving by multiplication requires the
    denominator to be nonzero. -/
theorem hs_exact_division (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ax : Aligned Q e x) (ay : Aligned Q e y) :
    ∃ z, Aligned Q e z ∧ (∀ t, hs_div Q e o x y t ↔ t = z) ∧
      (z = o ↔ x = o ∨ y = o) ∧ (y ≠ o → ∀ t, am_mul Q e o t y x ↔ t = z) := by
  obtain ⟨z,d,az⟩ := hs_div_total w ax ay
  have single (t : X) : hs_div Q e o x y t ↔ t = z := by
    refine ⟨fun h => pin (rw_exact pin az) (hs_div_unique w h d am_refl am_refl),?_⟩
    rintro rfl
    exact d
  have zero (t : X) : SameRow Q t o ↔ t = o := by
    refine ⟨fun h => pin (rw_exact pin (am_null w)) h,?_⟩
    rintro rfl
    exact am_refl
  refine ⟨z,az,single,(zero z).symm.trans ((hs_div_zero w d).trans ?_),?_⟩
  · exact ⟨fun h => h.imp (zero x).mp (zero y).mp,fun h => h.imp (zero x).mpr (zero y).mpr⟩
  intro ny t
  exact (hs_div_exact w ay (fun h => ny ((zero y).mp h))).symm.trans (single t)

/-- A single pair records the logical limits as equivalences and
    verifies the two sides of the scalar division test at every
    reading point. -/
theorem hs_exact_truth (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      pure_record K (pure_record L (
        ((∀ Z : Prop, ∃ x, ReadsBit K Z x) ↔ ∀ Z : Prop, Z ∨ ¬ Z) ∧
        ((∀ Z : Prop, ∃ x, ReadsBit K Z x ∧ Z = AtUnit K x) ↔
          (∀ Z : Prop, Z ∨ ¬ Z) ∧ (∀ Z W : Prop, (Z ↔ W) → Z = W)) ∧
        ((∀ (A : Type) (B : A → Type) (f g : ∀ a, B a) x,
          ReadsBit K (f = g) x ↔ ReadsBit L (∀ a, f a = g a) x) ↔
          ∀ (A : Type) (B : A → Type) (f g : ∀ a, B a), (∀ a, f a = g a) → f = g) ∧
        ∀ x y, Aligned Q e x → Aligned Q e y →
          ∃ z, Aligned Q e z ∧ (∀ t, hs_div Q e o x y t ↔ t = z) ∧
            (z = o ↔ x = o ∨ y = o) ∧ (y ≠ o → ∀ t, am_mul Q e o t y x ↔ t = z) ∧
            ∀ u, ReadsBit K (z = o) u ↔ ReadsBit L (x = o ∨ y = o) u)) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨e,o,K,L,s,pin,ra_origin w,(au_both (rax_solution_iff.mp s)).mpr
    ⟨hs_exact_truth_total s,hs_exact_truth_literal s pin,hs_exact_truth_sections s,?_⟩⟩
  intro x y ax ay
  obtain ⟨z,az,unique,zero,back⟩ := hs_exact_division w pin ax ay
  exact ⟨z,az,unique,zero,back,(hs_exact_profile s _ _).mp zero⟩

#print axioms hs_exact_truth_total
#print axioms hs_exact_truth_literal
#print axioms hs_exact_truth_sections
#print axioms hs_exact_division
#print axioms hs_exact_truth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
