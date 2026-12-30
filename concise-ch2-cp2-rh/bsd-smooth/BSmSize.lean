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

/-- Read the magnitude of an existing signed entry by its count
    representative, using precisely the two signs in Box. -/
def BSmSize (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (d a : X) : Prop :=
  rc_count Q e o a ∧ ∃ u, F d u ∧ (SameRow Q u a ∨ IntrinsicSum Q a u o)

/-- The same scan with each magnitude in place of the signed entry
    exists and bounds the original sum. -/
theorem bsm_size (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (read : BOScan Q e o F o n x) :
    ∃ a, BOScan Q e o (BSmSize Q e o F) o n a ∧ Box Q e o x a := by
  refine read (fun j y => ∃ b, BOScan Q e o (BSmSize Q e o F) o j b ∧ Box Q e o y b) ?_ ?_
  · intro i y io yo
    exact ⟨o,bo_start io am_refl,o,rc_null am_refl,bo_inside w,.inl yo⟩
  rintro i j y z hi ⟨b,old,box⟩ ij next
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨hit,u,ju,yu⟩ := next.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨c,hc,sign⟩ : ∃ c, rc_count Q e o c ∧ (SameRow Q u c ∨ IntrinsicSum Q c u o) := by
    rcases data.2.1 j u hj nj ju with hu|⟨c,hc,cu⟩
    · exact ⟨u,hu,.inl am_refl⟩
    exact ⟨c,hc,.inr cu⟩
  obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  exact ⟨d,bo_next hi old ij (.inl ⟨hit,c,⟨hc,u,ju,sign⟩,bc⟩),
    be_plus w box ⟨c,hc,bo_inside w,sign⟩ yu bc⟩

/-- Taking a magnitude before the sum preserves each two-sided estimate. -/
theorem bsm_charge (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k)
    (ha : BSmSize Q e o F d a) (ka : am_mul Q e o k a x)
    (price : ∀ u v, F d u → am_mul Q e o k u v → Box Q e o v z) : Box Q e o x z := by
  obtain ⟨_,u,du,sign⟩ := ha
  obtain ⟨v,ku,_⟩ := am_total w (cd_axis w hk) u
  have small := price u v du ku
  rcases sign with ua|au
  · exact bo_box w (am_congr w ku ka am_refl ua) small
  exact be_neg w (ag_distrib w (an_swap w au) ku ka (am_zero_right w (cd_axis w hk))) small

#print axioms BSmSize
#print axioms bsm_size
#print axioms bsm_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
