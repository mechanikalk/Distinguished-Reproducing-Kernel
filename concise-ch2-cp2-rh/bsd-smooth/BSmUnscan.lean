import BQrReturn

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

/-- Compare two consecutive running sums in the same square.
    The first difference recovers the reading at the later endpoint. -/
theorem bsm_unscan (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o I)
    (all : ∀ n a b, rc_count Q e o n → Within Q e o n z →
      BOScan Q e o F o n a → BOScan Q e o I o n b → SameRow Q a b) :
    ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n z →
      F n x → I n y → SameRow Q x y := by
  intro n x y hn nn nz nx ny
  obtain ⟨d,hd,dn⟩ := (rc_cases hn).resolve_left nn
  obtain ⟨a,old⟩ := bo_exists w src (rc_null am_refl) hd
  obtain ⟨b,prior⟩ := bo_exists w out (rc_null am_refl) hd
  have ab := all d a b hd (within_trans w ⟨e,count_one w,dn⟩ nz) old prior
  obtain ⟨s,ax⟩ := (an_group w).reversible.toProbeSum.total a x
  obtain ⟨t,by'⟩ := (an_group w).reversible.toProbeSum.total b y
  have st := all n s t hn nz
    (bo_next hd old dn (.inl ⟨cd_zero w hn am_refl,x,nx,ax⟩))
    (bo_next hd prior dn (.inl ⟨cd_zero w hn am_refl,y,ny,by'⟩))
  exact (an_group w).cancel ((ag_rows w ab am_refl am_refl).mp ax) by' st

/-- Taking both differences of a double total recovers the original
    entries through the same endpoint, including the one at the unit. -/
theorem bsm_twice (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o I)
    (all : ∀ n a b, rc_count Q e o n → Within Q e o n z →
      BOTotal Q e o F n a → BOTotal Q e o I n b → SameRow Q a b) :
    ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n z →
      F n x → I n y → SameRow Q x y := by
  refine bsm_unscan w src out ?_
  intro n a b hn nz left right
  rcases hs_row_cases w n o with no|nn
  · exact am_trans (bk_empty w no left) (am_rev (bk_empty w no right))
  exact bsm_unscan w (bo_sum_data w src) (bo_sum_data w out) all n a b hn nn nz left right

#print axioms bsm_unscan
#print axioms bsm_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
