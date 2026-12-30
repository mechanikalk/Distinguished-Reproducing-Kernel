import ThermalIntervalFamily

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

/-- Form an intervening measured shell at arbitrary strict endpoints.
    Both weighted channels multiply to the supplied outer readings.
    There is no change of representative of either endpoint. -/
theorem thermal_weight_quotient (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (xx : ap_value Q e o x x r) (zz : ap_value Q e o z z s)
    (rs : ro_less Q e o r s)
    (first : WeightedStep Q e o K L a b x y q R S V)
    (last : WeightedStep Q e o K L a b z i p T U W) :
    ro_positive Q e o R ∧ ro_positive Q e o S ∧ ro_real_square Q e o V ∧
    IntrinsicSum Q S V R ∧
    ∃ u y' q' R' S' V', ¬ SameRow Q u o ∧ WeightedStep Q e o K L a b u y' q' R' S' V' ∧
      am_mul Q e o R R' T ∧ am_mul Q e o S S' U := by
  obtain ⟨h,_,_,_,_,_,_,_,_,_,_,_,_,rx,ry,px,_,_,_,_,db,cb₀,_,pa,ve,vc,vj⟩ := first
  obtain ⟨H,_,_,_,_,_,_,_,_,_,_,_,_,rz,_,pz,_,_,_,_,db₁,cb₁,_,pa₁,ve₁,vc₁,_⟩ := last
  have er := (shell_equations (m:=o) w xx).1.mp rx.1
  have es := (shell_equations (m:=o) w zz).1.mp rz.1
  have ph := compact_positive w rx.1
  obtain ⟨k,_,hk,_⟩ := thermal_divide w ph (compact_positive w rz.1)
  obtain ⟨m,pm,em⟩ := (ro_dilate w ph (am_one_right w (ad_axis w hk)) hk).mpr
    ((thermal_translate w er es).mp rs)
  obtain ⟨u,hu⟩ := (shell_compact_range w).mpr ⟨m,em,pm.1⟩
  obtain ⟨g,uu,_⟩ := ap_total w u u
  have eg := (shell_equations (m:=o) w uu).1.mp hu
  have nu : ¬ SameRow Q u o := fun uo =>
    pm.2 (am_trans ((an_group w).cancel em eg am_refl) ((ah_anisotropic w uu).mpr uo))
  obtain ⟨y',q',R',S',V',step⟩ := thermal_step_exists w k' l' ca cb u
  obtain ⟨pd,nj⟩ := thermal_transport_signs w k' l' ry
  have pv := rpow_positive w ((thermal_amplitude w k' rx.2.2.1).2 _ px).1 pa
  have py := compact_positive w ry.1
  obtain ⟨_,yy,_,cj⟩ := thermal_coefficients w k' l' ry
  refine ⟨ro_times w pv pd ve,ro_times w pv (ro_times w py py yy) vc,
    ro_product w pv.1 nj vj,ag_distrib w cj vc vj ve,u,y',q',R',S',V',nu,step,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ru,_,pu,_,_,_,_,db',cb',_,pa',ve',vc',_⟩ := step
  have hk' := am_move w hk am_refl (hs_unique w hu ru.1) am_refl
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' rx
  obtain ⟨_,kk,kc,_⟩ := thermal_coefficients w k' l' ru
  obtain ⟨_,HH,HC,_⟩ := thermal_coefficients w k' l' rz
  have cc := aq_quad w hk' hk' hh kk HH
  have dd := aq_quad w hk' cc hc kc HC
  have pp := thermal_amp_mul w k' rx.2.2.1 ru.2.2.1 rz.2.2.1 dd px pu pz
  have vv := (rpow_product w pp pa pa').mp pa₁
  exact ⟨aq_quad w vv ((rpow_product w dd db db').mp db₁) ve ve' ve₁,
    aq_quad w vv ((rpow_product w cc cb₀ cb').mp cb₁) vc vc' vc₁⟩

#print axioms thermal_weight_quotient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
