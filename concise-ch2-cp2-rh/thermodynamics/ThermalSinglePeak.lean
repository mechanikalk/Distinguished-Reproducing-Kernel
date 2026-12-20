import ThermalFrameSplit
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

/-- The inverse radius is attained on the scaled input. Equality in
    the contact comparison singles out this row in any direction. -/
theorem thermal_inverse_contact (w : rw_marked Q e o f M D P) (ee : Q e e)
    (xx : ap_value Q e o x x m) (pm : ro_positive Q e o m) (mp : am_mul Q e o m p e) :
    ∃ u, am_mul Q e o p x u ∧ Q x u ∧ ap_value Q e o u u p ∧
      ∀ z, Q x z → ap_value Q e o z z p → SameRow Q z u := by
  have pp := inverse_positive w pm mp
  have rp := ad_axis w (am_reverse w mp)
  obtain ⟨u,px,_⟩ := am_total w rp x
  have ux := ap_linear w xx px (am_reverse w mp)
  have hit := (thermal_contact_one w ee).mpr ux
  have uu := ah_right w ux (ro_self w pp.1) px am_one_left
  refine ⟨u,px,w.1 _ _ hit,uu,?_⟩
  intro z xz zz
  have uz := ap_linear w ((thermal_contact_one w ee).mp xz) px (am_one_right w rp)
  have zu := ap_swap w uz (ro_self w pp.1)
  obtain ⟨_,gg,_⟩ := am_total w rp p
  exact ge_touch ((rm_cauchy w zz uu zu uz gg gg).2.1.mp am_refl) (w.1 _ _ xz) hit

/-- A unique blank rules out every row whose inverse radius is
    smaller than the observed one, including arbitrary nonscalar rows. -/
theorem thermal_no_lower_contact (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {E' : X → Prop} (single : SingleBlank Q e o L E' q) (shell : RadialCell Q e o h q t)
    (ex : E' x) (xx : ap_value Q e o x x m) (pm : ro_positive Q e o m)
    (mp : am_mul Q e o m p e) : ¬ ro_less Q e o p t := by
  intro lt
  have test := (thermal_contact_cell w ee kc lp).2
  obtain ⟨y,z,xy,xz,yy,zz,ne⟩ := thermal_frame_split w ee two xx pm mp lt
  exact thermal_blank_disjoint single
    ⟨y,z,⟨thermal_blank_read w shell yy,x,ex,(test x y).1.mpr xy⟩,
         ⟨thermal_blank_read w shell zz,x,ex,(test x z).1.mpr xz⟩,ne⟩

/-- A singleton contact shell recovers an attained positive maximum.
    No starting point, list of labels or iteration is required. -/
theorem thermal_single_peak (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {E' : X → Prop} (single : SingleBlank Q e o L E' q) (shell : RadialCell Q e o h q t) :
    ∃ x m, RadiusPeak Q e o E' x m ∧ ro_positive Q e o m ∧ am_mul Q e o m t e ∧
      ∀ y, E' y → ap_value Q e o y y m → SameRow Q y x := by
  have test := (thermal_contact_cell w ee kc lp).2
  have witness := single
  obtain ⟨z,⟨read,x,ex,lx⟩,one⟩ := witness
  have xz := (test x z).1.mp lx
  have zz := thermal_blank_point w shell read
  obtain ⟨m,xx,_⟩ := ap_total w x x
  have pm : ro_positive Q e o m := ⟨ro_diag w xx,fun mo =>
    (am_is_zero w).mpr ((ah_anisotropic w xx).mp mo) z xz⟩
  obtain ⟨p,pp,mp,_⟩ := thermal_divide w pm (ro_unit w)
  have le := (thermal_contact_floor w ee xx zz xz (thermal_le_same w am_refl) pm mp).1
  have pt : SameRow Q p t := by
    rcases ro_total w (ro_self w pp.1) (ro_self w (ro_diag w zz)) with eq|lt|gt
    · exact eq
    · exact (thermal_no_lower_contact w ee kc lp two single shell ex xx pm mp lt).elim
    exact (ro_strict w (thermal_le_lt w le gt) am_refl).elim
  have mt := am_move w mp am_refl pt am_refl
  refine ⟨x,m,⟨ex,xx,?_⟩,pm,mt,?_⟩
  · intro y n ey yy
    rcases ro_total w (ro_self w (ro_diag w yy)) (ro_self w pm.1) with eq|lt|gt
    · exact thermal_le_same w eq
    · exact thermal_weak lt
    have pn := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pm) gt)
    obtain ⟨v,_,nv,_⟩ := thermal_divide w pn (ro_unit w)
    exact (thermal_no_lower_contact w ee kc lp two single shell ey yy pn nv (thermal_contact_order w pm gt mt nv)).elim
  intro y ey yy
  obtain ⟨u,tx,_,_,tie⟩ := thermal_inverse_contact w ee xx pm mt
  obtain ⟨v,ty,yv,vv,_⟩ := thermal_inverse_contact w ee yy pm mt
  have vz := one v ⟨thermal_blank_read w shell vv,y,ey,(test y v).1.mpr yv⟩
  exact (am_cancel w (inverse_positive w pm mt).2 ty tx).mpr (am_trans vz (tie _ xz zz))

#print axioms thermal_inverse_contact
#print axioms thermal_no_lower_contact
#print axioms thermal_single_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
