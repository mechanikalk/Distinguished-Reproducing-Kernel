import RHColumns
import RHEnergy
import RHInterior

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i z n u h x j a b v g : X}
variable {S : X → Prop} {K L : X → X → X → Prop}

/-- Multiply the old balance by the positive norm, then add the two
    increments. The pairing is linear in the second slot for this norm
    because it is self-adjoint. -/
theorem norm_energy (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (pos : ro_positive Q e o n) (step : NormStep Q e o z n u h x j)
    (bal : Energy Q e o z u h) : Energy Q e o z x j := by
  obtain ⟨_,r,zu,hj,nu,bx⟩ := step
  obtain ⟨m,a,p,b,pm,pa,zp,ab,hb⟩ := bal
  have rn := ad_axis w nu
  obtain ⟨M',nm,_⟩ := am_total w rn m
  obtain ⟨A,na,_⟩ := am_total w rn a
  obtain ⟨P',np,_⟩ := am_total w rn p
  obtain ⟨B,nb,_⟩ := am_total w rn b
  have work : ro_positive Q e o A :=
    ⟨ro_product w pos.1 pa.1 na,fun z' => ((am_zero w na).mp z').elim pos.2 pa.2⟩
  have scaled : Energy Q e o z r h :=
    ⟨M',A,P',B,ro_product w pos.1 pm nm,work,packet_commute w nm zp np,
      ag_distrib w ab na np nb,aq_second w hb (ro_self w pos.1) nu nb⟩
  exact energy_add w rz scaled (fun _ => edge_gain w pos (ro_unit w) nu zu hj am_one_left bx)

/-- The reading is the norm of a nonzero prime recovered from the edge. -/
theorem edge_positive (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (edge : ReadingEdge Q e o S K L a b n) : ro_positive Q e o n := by
  obtain ⟨_,hp,_,pn⟩ := prime_of_edge w pin hi eq k' l' edge
  have live := fun h => hp.2.1 ((norm_zero w pn).mp h)
  obtain ⟨_,pt,nt⟩ := pn
  exact ⟨rr_norm w pt nt,live⟩

/-- The complementary column starts at the unit pair after the first
    edge. Each subsequent reading preserves positive work. -/
theorem second_energy (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : AfterFirst Q e o S K L z b u h v g) :
    Energy Q e o z v g := by
  refine path (fun _ _ _ v g => Energy Q e o z v g) ?_ ?_
  · intro _ _ _ _ _ _
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
    exact ⟨o,e,o,e,ro_zero,ro_unit w,am_zero_right w rz,zero.2,ap_scalar w am_unit⟩
  intro _ _ _ _ _ _ _ _ _ _ _ bal edge _ step
  exact norm_energy w rz (edge_positive w pin hi eq k' l' edge) step bal

#print axioms norm_energy
#print axioms edge_positive
#print axioms second_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
