import ThermalCoupledProducts
import ThermalRatioExchange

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

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- For a positive count and its reciprocal the reciprocal is at
    most the unit. The first pair sum cannot exceed a larger count. -/
theorem thermal_reciprocal_sum (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : am_mul Q e o m p e) (ma : IntrinsicSum Q m p a) :
    RadialLe Q e o e m ∧ RadialLe Q e o p e ∧
    ∀ n, rc_count Q e o n → ro_less Q e o m n → RadialLe Q e o a n := by
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  obtain ⟨j,cj,ej⟩ := thermal_count_before w cm pm
  have em : RadialLe Q e o e m := ⟨j,roc_nonnegative w cj,ej⟩
  have pe := thermal_le_scale w (inverse_positive w pm mp).1 em
    (am_one_right w (ad_axis w (am_reverse w mp))) (am_reverse w mp)
  refine ⟨em,pe,?_⟩
  intro n cn mn
  obtain ⟨g,cg,ng,mg⟩ := (roc_gap w cm cn).mp mn
  obtain ⟨l,cl,el⟩ := thermal_count_before w cg ⟨roc_nonnegative w cg,ng⟩
  exact thermal_le_add w (thermal_le_same w am_refl)
    (thermal_le_trans w pe ⟨l,roc_nonnegative w cl,el⟩) ma mg

/-- The inverse-product equation 9/G=3+4/F transfers strict
    order from F to G. Compare with the same unit on both sides. -/
theorem thermal_pair_order_transfer (w : rw_marked Q e o f M D P)
    (pc : ro_positive Q e o c) (pd : ro_positive Q e o d)
    (pf : ro_positive Q e o F)
    (pk : ro_positive Q e o k) (fl : ro_less Q e o F l)
    (fi : am_mul Q e o F i e) (gj : am_mul Q e o G j e)
    (ci : am_mul Q e o c i h) (sh : IntrinsicSum Q s h v) (dj : am_mul Q e o d j v)
    (la : am_mul Q e o l a e) (kb : am_mul Q e o k b e)
    (ca : am_mul Q e o c a x) (sx : IntrinsicSum Q s x y) (db : am_mul Q e o d b y) :
    ro_less Q e o G k := by
  have ai := thermal_contact_order w pf fl fi la
  have xh := (ro_dilate w pc ca ci).mp ai
  have bj := (ro_dilate w pd db dj).mpr ((thermal_translate w sx sh).mp xh)
  exact thermal_contact_order w (inverse_positive w pk kb) bj (am_reverse w kb) (am_reverse w gj)

#print axioms thermal_reciprocal_sum
#print axioms thermal_pair_order_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
