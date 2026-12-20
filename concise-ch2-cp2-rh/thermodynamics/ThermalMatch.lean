import ThermalFactors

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

/-- Below the unit, increasing a count decreases the power.
    Compare the two powers of the reciprocal in the same unit. -/
theorem thermal_power_reverse (w : rw_marked Q e o f M D P)
    (pp : ro_positive Q e o p) (pe : ro_less Q e o p e)
    (pa : rpow_at Q e o p a u) (pn : rpow_at Q e o p n v)
    (na : ro_less Q e o n a) : ro_less Q e o u v := by
  obtain ⟨i,ri,_,_,pi,_⟩ := am_inverse w pa.1 pp.2
  have ei := (ro_dilate w pp (am_one_right w pa.1) pi).mpr pe
  obtain ⟨x,_,ix,_⟩ := rpow_total w ri (rpow_count pa)
  obtain ⟨y,_,iy,_⟩ := rpow_total w ri (rpow_count pn)
  have ux := (rpow_product w pi pa ix).mp (rpow_unit w (rpow_count pa))
  have vy := (rpow_product w pi pn iy).mp (rpow_unit w (rpow_count pn))
  have ru := rpow_axis w pa
  have rv := rpow_axis w pn
  obtain ⟨t,uv,_⟩ := am_total w ru v
  have ty := am_compose w uv vy (am_one_right w ru)
  have tx := am_compose w (aq_comm w uv rv) ux (am_one_right w rv)
  exact (ro_dilate w (ro_times w (rpow_positive w pp pa) (rpow_positive w pp pn) uv)
    ty tx).mp (rpow_increasing w ei iy ix na)

/-- Two independent counts of the measured amplitude and determinant.
    Equality and both strict orders are read off without a limit. -/
theorem thermal_metric_compare (w : rw_marked Q e o f M D P)
    (pp : ro_positive Q e o p) (pe : ro_less Q e o p e)
    (sq : am_mul Q e o p p m) (bb : IntrinsicSum Q b b n)
    (pa : rpow_at Q e o p a u) (mb : rpow_at Q e o m b v) :
    (SameRow Q u v ↔ SameRow Q a n) ∧
    (ro_less Q e o u v ↔ ro_less Q e o n a) ∧
    (ro_less Q e o v u ↔ ro_less Q e o a n) := by
  obtain ⟨y,_,py,_⟩ := rpow_total w pa.1 (rpow_count mb)
  have pn := rpow_add w py py bb ((rpow_product w sq py py).mp mb)
  have same : SameRow Q a n → SameRow Q u v := rpow_congr w pa pn am_refl
  have left := thermal_power_reverse w pp pe pa pn
  have right := thermal_power_reverse w pp pe pn pa
  have cases := ro_total w (rc_self w (rpow_count pa)) (rc_self w (rpow_count pn))
  refine ⟨⟨?_,same⟩,⟨?_,left⟩,⟨?_,right⟩⟩
  · intro uv
    rcases cases with eq|lt|gt
    · exact eq
    · exact False.elim (ro_strict w (right lt) (am_rev uv))
    exact False.elim (ro_strict w (left gt) uv)
  · intro uv
    rcases cases with eq|lt|gt
    · exact False.elim (ro_strict w uv (same eq))
    · exact False.elim (ro_reverse w uv (right lt))
    exact gt
  intro vu
  rcases cases with eq|lt|gt
  · exact False.elim (ro_strict w vu (am_rev (same eq)))
  · exact lt
  exact False.elim (ro_reverse w vu (left gt))

/-- The comparison on the metric face can be read on the curvature
    face. The same nonzero factor J^b multiplies both readings. -/
theorem thermal_curvature_compare (w : rw_marked Q e o f M D P)
    (pp : ro_positive Q e o p) (pe : ro_less Q e o p e)
    (sq : am_mul Q e o p p m) (pj : ro_positive Q e o j) (mj : am_mul Q e o m j q)
    (bb : IntrinsicSum Q b b n) (pa : rpow_at Q e o p a u) (mb : rpow_at Q e o m b v)
    (jb : rpow_at Q e o j b E) (qb : rpow_at Q e o q b C) (eu : am_mul Q e o E u H) :
    (SameRow Q H C ↔ SameRow Q a n) ∧
    (ro_less Q e o H C ↔ ro_less Q e o n a) ∧
    (ro_less Q e o C H ↔ ro_less Q e o a n) := by
  obtain ⟨eq,lt,gt⟩ := thermal_metric_compare w pp pe sq bb pa mb
  have pos := rpow_positive w pj jb
  have ev := aq_comm w ((rpow_product w mj mb jb).mp qb) (rpow_axis w jb)
  exact ⟨(am_cancel w pos.2 eu ev).symm.trans eq,
    (ro_dilate w pos eu ev).symm.trans lt,(ro_dilate w pos ev eu).symm.trans gt⟩

#print axioms thermal_power_reverse
#print axioms thermal_metric_compare
#print axioms thermal_curvature_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
