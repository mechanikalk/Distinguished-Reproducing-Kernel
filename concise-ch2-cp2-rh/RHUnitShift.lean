import RHLocalLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {S : X → Prop}

/-- Opposite generators of the first prime have the same image and norm.
    Their adjoint traces are negatives of one another and cannot coincide.
    Consequently the shift of the generator does not descend to the image. -/
theorem unit_shift (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x) :
    ∃ p q n u v z t, PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
      NormAt Q e o p n ∧ NormAt Q e o q n ∧ SameImage Q e S p q ∧
      am_star Q e o p u ∧ am_star Q e o q v ∧ SplitAt Q e o n z p u ∧
      SplitAt Q e o n t q v ∧ ¬ SameRow Q z t := by
  have g := an_group w
  obtain ⟨p,n,ei,_,pn,atom⟩ := first_atom w hi
  obtain ⟨k,ek,_⟩ := g.inverse e
  have hk := unit_neg w (unit_one w hi) ek
  obtain ⟨q,kp,_⟩ := am_total w (gaussian_axis w hk.1) p
  have pq := ad_right w g ek am_one_left kp am_zero_left
  have ass : Associate Q e o i p q := ⟨k,hk,kp⟩
  have hp := (prime_iff_atom w hi).mpr atom
  have hq := (prime_iff_atom w hi).mpr (atom_associate w hi atom ass)
  have img := (same_image_iff w pin hi eq hq.1 hq.2.1).mpr ass
  have rev := (same_image_iff w pin hi eq hp.1 hp.2.1).mpr (associate_back w ass)
  have qn := image_norm w pin hi eq hp.1 hp.2.1 rev pn
  obtain ⟨u,sp,pu⟩ := id pn
  obtain ⟨v,sq,qv⟩ := id qn
  obtain ⟨z,_,left,_⟩ := split_shift w pin (am_star_axis w (am_star_rev w sp)) pu
  obtain ⟨t,_,right,_⟩ := split_shift w pin (am_star_axis w (am_star_rev w sq)) qv
  refine ⟨p,q,n,u,v,z,t,hp,hq,pn,qn,img,sp,sq,left,right,?_⟩
  intro same
  obtain ⟨_,_,A,nz,je,trace⟩ := left
  have other := split_sum w right ((ag_rows w am_refl same am_refl).mp nz) je
  obtain ⟨d,ud⟩ := g.reversible.toProbeSum.total u v
  have zero := am_star_congr w (ap_star_add w sp sq pq ud) am_star_zero am_refl
  have uv := (ag_rows w am_refl am_refl zero).mp ud
  have neg := raq_medial w pq uv trace other (g.reversible.toProbeSum.zero (ra_origin w) o).1
  have az := (an_fixed w neg).mp am_refl
  have one : Whole Q e o e := .inl (count_one w)
  have ee := gaussian_trace w hi one one (am_one_right w (turn_axis w hi)) ei sp trace
  exact am_one_live w ((an_fixed w ((ag_rows w am_refl am_refl az).mp ee)).mp am_refl)

#print axioms unit_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
