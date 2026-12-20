import ThermalFeedbackInverse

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

/-- Feed the two labels of the same cell back as the next two
    inputs. They are in contact exactly when reversal negates the
    original pairing, including the case of a zero pairing. -/
theorem thermal_feedback_skew (w : rw_marked Q e o f M D P)
    (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (yx : ap_value Q e o y x b)
    (out : K x y k) (other : L x y l) :
    Q k l ↔ IntrinsicSum Q a b o := by
  obtain ⟨c,hc,ck⟩ := (hs_compact w).mp ((k' _ _ _).mp out)
  obtain ⟨d,m,hd,dm,inv⟩ := (hs_partner w).mp ((l' _ _ _).mp other)
  have inverse := thermal_feedback_inverse w ee (cube_input w ck).2 inv
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨i,u,hi,hu,ea,iu⟩ := repeat_shifts w two xy
  obtain ⟨j,v,hj,hv,eb,jv⟩ := repeat_shifts w two yx
  constructor
  · intro contact
    have km := (inverse.mp contact).1
    obtain ⟨n,vn,_⟩ := denominator_cube w (hs_axis w hv)
    have mn := cube_adjoint w (hs_adjoint w hd hv) dm vn
    have nk := am_star_congr w mn (am_star_rev w km) am_refl
    obtain ⟨h,vv,vh⟩ := vn
    have vk : hs_cube Q e o v k := ⟨h,vv,am_move w vh am_refl am_refl nk⟩
    obtain ⟨_,cj,_⟩ := am_total w (hs_axis w hc) j
    have vu := repeat_modulus w (hs_adjoint w hc hj) (hs_adjoint w hv hu) ck vk cj
    exact thermal_skew_center w two ea eb iu jv
      (am_move w cj (hs_unique w hc hi) am_refl am_refl) (aq_comm w vu (hs_axis w hu))
  intro skew
  have hj' : hs_pair Q e o false e x e y j := (hs_affine w).mpr ⟨a,b,xy,skew,eb⟩
  have cd := am_star_move w (hs_adjoint w hc hj) am_refl (hs_unique w hj' hd)
  have km := cube_adjoint w cd ck dm
  refine inverse.mpr ⟨km,?_⟩
  rcases inv with ⟨mo,_⟩|ml
  · have pole := (l' x y o).mpr ((hs_partner w).mpr ⟨d,m,hd,dm,.inl ⟨mo,am_refl⟩⟩)
    have hit := (((thermal_contact_cell w ee k' l').2 x y).1.mp pole)
    have ae := ap_unique w xy ((thermal_contact_one w ee).mp hit)
    have be := ap_unique w yx ((thermal_contact_one w ee).mp (w.1 _ _ hit))
    exact False.elim (ri_two_live w two
      ((an_group w).single two ((ag_rows w ae be am_refl).mp skew)))
  exact ml

#print axioms thermal_feedback_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
