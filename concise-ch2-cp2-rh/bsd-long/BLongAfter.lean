import BMagReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Count exactly the spacings strictly beyond the given cut. -/
def BLongAfter (Q : X → X → Prop) (e o r k x : X) : Prop :=
  (Within Q e o k r ∧ SameRow Q x o) ∨ (Smaller Q e o r k ∧ SameRow Q x e)

theorem blong_test (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    BFsTest Q e o (fun k => Within Q e o k r) := by
  constructor
  · intro k hk _
    rcases bsp_compare w hk (.inl hr) with kr|rk
    · exact .inl kr
    exact .inr (read_no_back w rk)
  intro k i _ _ ki
  constructor
  · rintro ⟨d,hd,kd⟩
    exact ⟨d,hd,(ag_rows w ki am_refl am_refl).mp kd⟩
  rintro ⟨d,hd,id'⟩
  exact ⟨d,hd,(ag_rows w ki am_refl am_refl).mpr id'⟩

theorem blong_after (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    BOData Q e o (BLongAfter Q e o r) := by
  refine ⟨?_,?_,?_⟩
  · intro k hk _
    rcases bsp_compare w hk (.inl hr) with kr|rk
    · exact ⟨o,.inl ⟨kr,am_refl⟩⟩
    exact ⟨e,.inr ⟨rk,am_refl⟩⟩
  · rintro k x _ _ (⟨_,xo⟩|⟨_,xe⟩)
    · exact .inl (rc_null xo)
    exact .inl (count_move w (count_one w) (am_rev xe))
  rintro k j x y hk nk kj hit other
  have same := (blong_test w hr).2 k j hk nk kj
  rcases hit with ⟨kr,xo⟩|⟨rk,xe⟩
  · exact am_trans xo (am_rev (other.resolve_right (fun bad =>
      read_no_back w bad.1 (same.mp kr))).2)
  exact am_trans xe (am_rev (other.resolve_left (fun bad =>
    read_no_back w rk (same.mpr bad.1))).2)

#print axioms BLongAfter
#print axioms blong_test
#print axioms blong_after
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
