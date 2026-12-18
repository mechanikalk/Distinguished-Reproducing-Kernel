import RHFrameStabilizer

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

variable {K L : X → X → X → Prop} {g h : X}
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

/-- The carried data are one unit anchor and a prescribed determinant.
    Orthogonality and the determinant are the tests on the companion. -/
def CarriedFrame (Q : X → X → Prop) (e o f d u v : X) :=
  PlaneFrame Q e o e u v ∧ wa Q e f o u v d

theorem companion (w : rw_marked Q e o f M D P) (uu : ap_value Q e o u u e)
    (phase : NormAt Q e o d e) :
    ∃ v, CarriedFrame Q e o f d u v ∧
      ∀ y, ap_value Q e o u y o → wa Q e f o u y d → SameRow Q y v := by
  obtain ⟨j,s,ju,read⟩ := frame_complete w uu (am_one_live w)
  obtain ⟨a,da,prod⟩ := phase
  have rd := am_star_axis w da
  obtain ⟨p,dj,_⟩ := am_total w rd j
  have t := frame_twist w s ⟨a,da,prod⟩ dj
  obtain ⟨v,pv,_⟩ := (an_group w).inverse p
  obtain ⟨b,db,_⟩ := (an_group w).inverse d
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have vu := hs_negate_pair w pv zero (ap_swap w t.2.2.2 am_star_zero)
  have vj := hs_negate_pair w pv db (read (wa_scale w ju dj (am_one_right w rd)))
  obtain ⟨c,cv⟩ := wa_total w v u
  have uv := wa_flip w (wa_compat w cv am_refl am_refl (ap_unique w (read cv) vj)) (an_swap w db)
  refine ⟨v,⟨⟨s.1,uu,hs_two_negatives w pv pv t.2.2.1,ap_swap w vu am_star_zero⟩,uv⟩,?_⟩
  intro y uy det
  exact frame_separates w s (ap_swap w uy am_star_zero) vu (read (wa_flip w det db)) vj

theorem companion_unique (w : rw_marked Q e o f M D P)
    (s : CarriedFrame Q e o f d u v) (t : CarriedFrame Q e o f d x y)
    (h : SameRow Q u x) : SameRow Q v y := by
  obtain ⟨j,base,_,read⟩ := frame_complete w s.1.2.1 s.1.1
  obtain ⟨b,db,_⟩ := (an_group w).inverse d
  have uy := ap_compat w t.1.2.2.2 (am_rev h) am_refl am_refl
  have det := wa_compat w t.2 (am_rev h) am_refl am_refl
  exact frame_separates w base (ap_swap w s.1.2.2.2 am_star_zero) (ap_swap w uy am_star_zero)
    (read (wa_flip w s.2 db)) (read (wa_flip w det db))

/-- Reconstructing after u ↦ −v returns the old u as companion,
    with exactly the same determinant. -/
theorem carried_next (w : rw_marked Q e o f M D P)
    (s : CarriedFrame Q e o f d u v) (neg : IntrinsicSum Q v x o) :
    CarriedFrame Q e o f d x u := by
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have xu := hs_negate_pair w neg zero (ap_swap w s.1.2.2.2 am_star_zero)
  obtain ⟨a,da,_⟩ := (an_group w).inverse d
  obtain ⟨b,det⟩ := wa_total w x u
  obtain ⟨j,_,_,read⟩ := frame_complete w s.1.2.1 s.1.1
  have xj := hs_negate_pair w neg (an_swap w da) (read (wa_flip w s.2 da))
  exact ⟨⟨s.1.1,hs_two_negatives w neg neg s.1.2.2.1,s.1.2.1,xu⟩,
    wa_compat w det am_refl am_refl (ap_unique w (read det) xj)⟩

#print axioms CarriedFrame
#print axioms companion
#print axioms companion_unique
#print axioms carried_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
