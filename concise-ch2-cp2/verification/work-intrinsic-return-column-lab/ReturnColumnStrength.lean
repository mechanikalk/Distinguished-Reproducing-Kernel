import ReturnColumnCodes

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

/-- Existence of some separated presentation for every symmetric table. -/
def col_universal :=
  ∀ (Z : Type) (P : Z → Z → Prop), (∀ x y, P x y → P y x) → col_model P

/-- Existence in Prop of small relational quotients. -/
def col_quotients :=
  ∀ (Z : Type) (E : Z → Z → Prop), (∀ x, E x x) →
    (∀ x y, E x y → E y x) → (∀ x y z, E x y → E y z → E x z) → col_codes E

theorem col_universal_iff : col_universal ↔ col_quotients := by
  constructor
  · intro m Z E refl sy tr
    obtain ⟨Y,G,tot,read⟩ := (col_model_sym sy).mp (m Z E sy)
    refine ⟨Y,G,tot,?_⟩
    intro x y p q xp yq
    apply Iff.trans _ (read xp yq)
    exact ⟨fun h z => ⟨tr y x z (sy x y h),tr x y z h⟩,fun u => (u y).mpr (refl y)⟩
  intro c Z P sy
  exact (col_model_sym sy).mpr (c Z (SameRow P) (fun _ _ => Iff.rfl)
    (fun _ _ h t => (h t).symm) (fun _ _ _ h k t => (h t).trans (k t)))

/-- It is enough and necessary to be able to *code* predicates up
to pointwise equivalence. Codes need not themselves be predicates. -/
theorem col_predicate_iff : col_universal ↔
    ∀ Z : Type, col_codes (fun p q : Z → Prop => ∀ t, p t ↔ q t) := by
  constructor
  · intro c Z
    exact col_universal_iff.mp c _ _ (fun _ _ => Iff.rfl)
      (fun _ _ h t => (h t).symm) (fun _ _ _ h k t => (h t).trans (k t))
  intro c Z P sy
  obtain ⟨Y,G,tot,read⟩ := c Z
  refine (col_model_sym sy).mpr ⟨Y,fun x => G (P x),fun x => tot (P x),?_⟩
  intro x y a b xa yb
  exact read xa yb

/-- An honest equality of predicates is a stronger specification for
the codes than equality in some carrier. -/
def col_pred_ext :=
  ∀ (Z : Type) (p q : Z → Prop), (∀ t, p t ↔ q t) → p=q

def col_membership (Z : Type) :
    Z ⊕ (Z → Prop) → Z ⊕ (Z → Prop) → Prop
  | .inl x,.inr p => p x
  | .inr p,.inl x => p x
  | .inl _,.inl _ => False
  | .inr _,.inr _ => False

theorem col_literal_iff : col_pred_ext ↔
    ∀ (Z : Type) (P : Z → Z → Prop), (∀ x y, P x y → P y x) →
      ∀ x y, SameRow P x y → P x = P y := by
  constructor
  · exact fun ex Z P _ x y => ex Z (P x) (P y)
  intro lit Z p q h
  have sy : ∀ x y, col_membership Z x y → col_membership Z y x := by
    intro x y
    cases x <;> cases y <;> exact fun g => g
  have r : SameRow (col_membership Z) (.inr p) (.inr q) := by
    intro t
    cases t with
    | inl x => exact h x
    | inr _ => exact Iff.rfl
  have eq := lit _ (col_membership Z) sy _ _ r
  exact congrArg (fun row => fun x : Z => row (.inl x)) eq

theorem col_literal_propext (ex : col_pred_ext) (p q : Prop) (h : p ↔ q) : p=q :=
  congrArg (fun f => f True) (ex Prop (fun _ => p) (fun _ => q) (fun _ => h))

theorem col_literal_model (ex : col_pred_ext) : col_universal := by
  apply col_predicate_iff.mpr
  intro Z
  refine ⟨Z → Prop, Eq, fun p => ⟨p,rfl⟩,?_⟩
  intro p q a b h k
  subst a
  subst b
  exact ⟨ex Z p q,fun eq => by subst q; exact fun _ => Iff.rfl⟩

#print axioms col_universal
#print axioms col_quotients
#print axioms col_universal_iff
#print axioms col_predicate_iff
#print axioms col_pred_ext
#print axioms col_membership
#print axioms col_literal_iff
#print axioms col_literal_propext
#print axioms col_literal_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
