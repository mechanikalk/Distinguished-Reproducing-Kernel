import AbcFoldRange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d f' g m n q r s t u v x y z : X}
variable {A D' E V W : X}

/-- The quotient of the power gap is both dE and at most d times
    the preceding power of v. The span comparison gives the other
    direction z ≤ dvE. Both bounds pass to the same row W = a(vE). -/
theorem abc_fold_ratio (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o u g v n r) (out : AbcPoint Q e o x y z m s)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ux : rpow_at Q e o u d x) (vz : rpow_at Q e o v d z)
    (hE : rc_count Q e o E) (dE : am_mul Q e o d E q) (gq : am_mul Q e o g q y)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : am_mul Q e o a b t)
    (hf : rc_count Q e o f') (bf : am_mul Q e o b f' E)
    (vf : am_mul Q e o v f' V) (tV : am_mul Q e o t V W)
    (az : am_mul Q e o a z A) (dW : am_mul Q e o d W D') :
    Within Q e o W A ∧ Within Q e o A D' := by
  have hv := (abc_positive w base).1
  have hz := (abc_positive w out).1
  have hV := count_mul w hv hf vf
  obtain ⟨T,hT,bV⟩ := cd_mul w hb hV
  have vE := raq_cross w bf vf bV
  have Vb := aq_comm w bV (cd_axis w hV)
  have aT := raq_cross w Vb ab (aq_comm w tV (cd_axis w hV))
  constructor
  · obtain ⟨l,hl,ld⟩ := (rc_cases hd).resolve_left nd
    obtain ⟨K,_,vl,_⟩ := rpow_total w (cd_axis w hv) hl
    have hK := abc_power_count w hv vl
    obtain ⟨L,_,dK⟩ := cd_mul w hd hK
    obtain ⟨hu,hg,nu,ng,_,ug,_⟩ := base
    obtain ⟨Y,Q',_,_,xY,_,_,gQ,QL⟩ := abc_fold_difference w hu nu hg ng ug hl ld ux vz vl dK
    have qQ := (am_cancel w ng gq gQ).mpr ((an_group w).cancel out.2.2.2.2.2.1 xY am_refl)
    have EK := (abc_order w hE hK).resolve_right fun KE =>
      read_no_back w ((abc_dilate w hK hE hd nd dK (am_move w dE am_refl am_refl qQ)).mp KE) QL
    have Tz := abc_mul_mono w hv hK (abc_within_self w v) EK vE ((rpow_step w vl ld).mp vz)
    exact abc_mul_mono w ha hz (abc_within_self w a) Tz aT az
  obtain ⟨R,hR,dT⟩ := cd_mul w hd hT
  obtain ⟨J,_,dV⟩ := cd_mul w hd hV
  have zR := abc_fold_range w base out hd nd ux vz hE dE gq (count_one w) hb am_one_left
    hf bf hV (am_one_right w (cd_axis w hV)) vf (abc_within_self w V)
    (aq_comm w dV (cd_axis w hV)) (am_compose w dV Vb dT)
  exact abc_mul_mono w ha hR (abc_within_self w a) zR az (raq_cross w dT aT dW)

#print axioms abc_fold_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
