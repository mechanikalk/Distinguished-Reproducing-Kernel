import ThermalCrossScale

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

/-- A pairing below the unit gives a positive partner label. -/
theorem thermal_cross_positive (w : rw_marked Q e o f M D P)
    (xv : ap_value Q e o x v a) (lx : ac_partner Q e o x v l)
    (ae : ro_less Q e o a e) : ro_positive Q e o l := by
  obtain ⟨i,m,fi,im,ml⟩ := (hs_partner w).mp lx
  obtain ⟨c,ac,_⟩ := (an_group w).inverse a
  obtain ⟨j,ej⟩ := (an_group w).reversible.toProbeSum.total e c
  have ji := hs_unique w ((hs_affine (sign := false) w).mpr ⟨a,c,xv,ac,ej⟩) fi
  have ja := ro_back w ej (an_swap w ac)
  obtain ⟨g,pg,ag⟩ := ae
  have pi := ro_pos_transfer w pg (am_trans ((an_group w).cancel ag (an_swap w ja) am_refl) ji)
  have pm := cube_positive w im pi
  rcases ml with ⟨mo,_⟩|ml
  · exact False.elim (pm.2 mo)
  exact inverse_positive w pm ml

/-- On a positive ratio below the unit the compact label is
    smaller than the compact label on the reverse crossing. -/
theorem thermal_cross_smaller (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (yz : ap_value Q e o y z b) (ky : ac_compact Q e o y z h)
    (ca : hs_cube Q e o a A) (ah : am_mul Q e o A h k)
    (ae : ro_less Q e o a e) : ro_less Q e o k h := by
  obtain ⟨j,fj,jh⟩ := (hs_compact w).mp ky
  obtain ⟨i,ei⟩ := (an_group w).reversible.toProbeSum.total e b
  have ij := hs_unique w ((hs_affine (sign := true) w).mpr ⟨b,b,yz,am_refl,ei⟩) fj
  have ph := cube_positive w jh (ro_pos_transfer w (ro_rise w (ro_unit w).1 pb ei) ij)
  obtain ⟨u,aa,au⟩ := ca
  have ue := thermal_positive_product_lt w pa pa ae ae aa am_one_left
  have lt := thermal_positive_product_lt w pa (ro_times w pa pa aa) ae ue au am_one_left
  have rh := am_star_axis w (ro_self w ph.1)
  exact (ro_dilate w ph (aq_comm w ah rh) (am_one_right w rh)).mp lt

#print axioms thermal_cross_positive
#print axioms thermal_cross_smaller
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
