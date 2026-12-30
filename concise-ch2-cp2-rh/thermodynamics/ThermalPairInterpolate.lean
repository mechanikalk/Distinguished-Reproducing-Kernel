import ThermalCellReturn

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

/-- A nonzero scalar pairing strictly inside the product of the two
    radii is attained on the requested shell. Divide the fixed row
    by the scalar, then use the two contacts above its inverse radius. -/
theorem thermal_pair_interpolate (w : rw_marked Q e o f M D P) (ee : Q e e)
    (uu : ap_value Q e o u u h) (pp : ap_value Q e o p p a)
    (na : ¬ SameRow Q a o) (rp : Aligned Q e p)
    (lt : ro_less Q e o a b) (prod : am_mul Q e o h m b) :
    ∃ v, ap_value Q e o v v m ∧ ap_value Q e o u v p := by
  have ph : ro_positive Q e o h := by
    obtain ⟨_,pg,ag⟩ := lt
    have pb := ro_rise w (ro_diag w pp) pg ag
    exact ⟨ro_diag w uu,fun z => pb.2 ((am_zero w prod).mpr (.inl z))⟩
  have np : ¬ SameRow Q p o := fun z => na ((ah_anisotropic w pp).mpr z)
  obtain ⟨i,ri,_,_,pi',_⟩ := am_inverse w rp np
  obtain ⟨d,iu,_⟩ := am_total w ri u
  obtain ⟨_,pd,_⟩ := am_total w rp d
  have pu := am_move w pd am_refl am_refl (am_rev (am_assoc w pi' iu am_one_left pd))
  obtain ⟨q,_,pq,qp,_⟩ := am_star_total w rp
  obtain ⟨_,mul,_⟩ := am_total w rp q
  have pa := am_move w mul am_refl am_refl (ap_unique w (hs_pair_product w qp mul) pp)
  obtain ⟨r,dd,_⟩ := ap_total w d d
  obtain ⟨_,ar,_⟩ := am_total w pp.1 r
  have ah := am_move w ar am_refl am_refl (ap_unique w (aq_norm w dd pu pq pa ar) uu)
  have pr : ro_positive Q e o r :=
    ⟨ro_diag w dd,fun z => ph.2 ((am_zero w ah).mpr (.inr z))⟩
  obtain ⟨s,_,_,_,rs,_⟩ := am_inverse w dd.1 pr.2
  have hs := am_compose w ah rs (am_one_right w pp.1)
  have sm := (ro_dilate w ph hs prod).mpr lt
  obtain ⟨_,_,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨v,_,dv,_,vv,_,_⟩ := thermal_frame_split w ee two dd pr rs sm
  exact ⟨v,vv,ap_linear w ((thermal_contact_one w ee).mp dv) pu (am_one_right w rp)⟩

#print axioms thermal_pair_interpolate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
