import ThermalUniform
import ThermalMultiplier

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

/-- At the denominator of the reciprocal ratio, transport of the
    shell response by D^m returns its measured quadrance exactly.
    The same gain m suppresses both responses at every diagonal
    output. Neither response is zero at any finite count. -/
theorem thermal_contact_response (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mh : IntrinsicSum Q m e h) (hh : IntrinsicSum Q h h a) :
    ∀ y x, K y y x → ∃ d j p q t l A B C E,
      K x x d ∧ ResponseShell Q e o L d j ∧ Amplitude Q e o K x o p ∧
      hs_read Q e o true e x e o q t ∧ rpow_at Q e o d m l ∧
      rpow_at Q e o p a A ∧ am_mul Q e o j A B ∧ am_mul Q e o l B q ∧
      am_mul Q e o m A C ∧ am_mul Q e o m B E ∧
      ro_positive Q e o C ∧ ro_less Q e o C e ∧
      ro_positive Q e o E ∧ ro_less Q e o E q ∧ ro_less Q e o q e := by
  intro y x yx
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨d,kd,pd⟩ := (compact_entries w k').2.2 x
  have rd := am_star_axis w (ro_self w pd.1)
  have td := thermal_floor w k' two yx kd
  have ed := ro_trans w (roc_next w two) td
  obtain ⟨_,H,_,q,t,_,j,_,xx,er,_,_,_,read,qt,ht,_,_,_,_,_,_,_,_,_,_,_,_,dj,_,_,_,_,
    _,_,⟨_,_,_,_,shell⟩,_⟩ := thermal_reading w k' l' kd
  have curve := (shell j).mpr am_refl
  obtain ⟨_,_,J,_,_,only,live,_⟩ := thermal_bounds w k' l' kd
  have pj := ro_pos_transfer w (live ed) (am_rev ((only j).mp curve))
  obtain ⟨⟨p,amp⟩,all⟩ := thermal_amplitude w k' kd
  obtain ⟨pp,g,pg,gd⟩ := all _ amp
  have ch := rc_succ cm mh
  obtain ⟨l,rl,dm,_⟩ := rpow_total w rd cm
  obtain ⟨v,dl,_⟩ := am_total w rd l
  have dh := rpow_succ dm mh dl
  obtain ⟨u,ru,ph,_⟩ := rpow_total w (ad_axis w pg) ch
  obtain ⟨A,uu,_⟩ := am_total w ru u
  have pa := rpow_add w ph ph hh uu
  have ga := (rpow_product w pg ph ph).mpr uu
  have va := (rpow_product w (am_reverse w gd) dh ga).mp (rpow_unit w ch)
  obtain ⟨B,ja,_⟩ := am_total w (am_star_axis w (ro_self w pj.1)) A
  have vb := raq_cross w ja va (am_one_right w (ad_axis w ja))
  obtain ⟨z,lz,_⟩ := am_total w rl B
  have lq := (am_cancel w pd.2 (thermal_reassociate w dl lz vb) dj).mpr am_refl
  have lq' := am_move w lz am_refl am_refl lq
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  obtain ⟨C,ma,_⟩ := am_total w (am_star_axis w (ro_self w pm.1)) A
  obtain ⟨E,mb,_⟩ := am_total w (ad_axis w ma) B
  have ml := thermal_dominate w two td dm
  have pl := rpow_positive w pd dm
  have lv := (ro_dilate w pl (am_one_right w rl) (aq_comm w dl rl)).mp ed
  have pA := rpow_positive w pp pa
  have pB := ro_times w pj pA ja
  have ce := (ro_dilate w pA (aq_comm w ma (ad_axis w (am_reverse w va)))
    (am_reverse w va)).mp (ro_trans w ml lv)
  have rb := am_closed w ja (ad_axis w (am_reverse w va))
  have eq := (ro_dilate w pB (aq_comm w mb rb) (aq_comm w lq' rb)).mp ml
  have pt := inverse_positive w (ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w er)) ht
  exact ⟨d,j,p,q,t,l,A,B,C,E,kd,curve,amp,read,dm,pa,ja,lq',ma,mb,
    ro_times w pm pA ma,ce,ro_times w pm pB mb,eq,t,pt,qt⟩

#print axioms thermal_contact_response
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
