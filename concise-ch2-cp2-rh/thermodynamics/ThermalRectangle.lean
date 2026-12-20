import ThermalProjectionIndex

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- Two independent count ranges may have different lengths.
    The second length gives the stride, and the product is the
    exact end of the index range, up to agreement of rows. -/
theorem thermal_rectangle (w : rw_marked Q e o f M D P)
    (ch : rc_count Q e o h) (ph : ro_positive Q e o h)
    (cH : rc_count Q e o H) (pH : ro_positive Q e o H) (prod : am_mul Q e o h H c) :
    rc_count Q e o c ∧ ro_positive Q e o c ∧
    (∀ a b, rc_count Q e o a → ro_less Q e o a h → rc_count Q e o b → ro_less Q e o b H →
      ∃ i, ProjectionIndex Q e o H a b i) ∧
    (∀ a b x y i j, rc_count Q e o a → rc_count Q e o b → rc_count Q e o x → rc_count Q e o y →
      ro_less Q e o b H → ro_less Q e o y H →
      ProjectionIndex Q e o H a b i → ProjectionIndex Q e o H x y j →
        (SameRow Q i j ↔ SameRow Q a x ∧ SameRow Q b y)) ∧
    ∀ i, (∃ a b, rc_count Q e o a ∧ ro_less Q e o a h ∧ rc_count Q e o b ∧
      ro_less Q e o b H ∧ ProjectionIndex Q e o H a b i) ↔ rc_count Q e o i ∧ ro_less Q e o i c := by
  have Hh := aq_comm w prod (am_star_axis w (rc_self w cH))
  refine ⟨count_mul w ch cH prod,ro_times w ph pH prod,?_,?_,?_⟩
  · intro a b _ _ _ _
    obtain ⟨p,Ha,_⟩ := am_total w (ad_axis w Hh) a
    obtain ⟨i,pb⟩ := (an_group w).reversible.toProbeSum.total p b
    exact ⟨i,p,Ha,pb⟩
  · intro a b x y i j ca cb cx cy bH yH
    exact thermal_index_same w pH ca cx (roc_nonnegative w cb) (roc_nonnegative w cy) bH yH
  intro i
  constructor
  · rintro ⟨a,b,ca,ah,cb,bH,p,Ha,pb⟩
    exact ⟨count_add w (count_mul w cH ca Ha) cb pb,
      thermal_index_below w pH ca ch ah bH ⟨p,Ha,pb⟩ Hh⟩
  rintro ⟨ci,ic⟩
  obtain ⟨a,p,b,t,ca,Ha,pb,cb,ct,bt,nt⟩ := count_remainder w ci cH pH.2
  have ah := (ro_dilate w pH Ha Hh).mpr (thermal_le_lt w ⟨b,roc_nonnegative w cb,pb⟩ ic)
  exact ⟨a,b,ca,ah,cb,⟨t,⟨roc_nonnegative w ct,nt⟩,bt⟩,p,Ha,pb⟩

#print axioms thermal_rectangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
