import BranchScaleRise

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- If a product exceeded the square of the common bound, the first
    factor would be positive. Comparing with the product of that factor
    and the bound would then force one of the two factors above it. -/
theorem branch_scale_product (w : rw_marked Q e o f M D P) :
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    ∀ d m i j k, rc_count Q e o d → ¬ SameRow Q d o → am_mul Q e o d d m →
      within d i → within d j → am_mul Q e o i j k → rc_count Q e o k →
      ¬ ro_less Q e o m k := by
  intro within d m i j k hd live dd hi hj ij hk lt
  have pd : ro_positive Q e o d := ⟨roc_nonnegative w hd,live⟩
  have ok := ro_trans w ((ro_pos_iff w).mp (ro_times w pd pd dd)) lt
  have pi : ro_positive Q e o i := ⟨roc_nonnegative w hi.1,
    fun z => ro_strict w ok (am_rev ((am_zero w ij).mpr (.inl z)))⟩
  obtain ⟨u,di,_⟩ := am_total w (ad_axis w dd) i
  have mu : ¬ ro_less Q e o m u := fun less => hi.2 ((ro_dilate w pd dd di).mpr less)
  rcases ro_total w (ro_self w (ro_times w pd pi di).1) (rc_self w hk) with same|low|high
  · exact mu (ro_lt_rows w lt am_refl (am_rev same))
  · exact hj.2 ((ro_dilate w pi (aq_comm w di (ad_axis w ij)) ij).mpr low)
  exact mu (ro_trans w lt high)

#print axioms branch_scale_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
