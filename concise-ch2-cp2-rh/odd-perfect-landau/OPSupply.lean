import OPLowBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The divisor z occurs in the reading of the full power of p in n. -/
def OPSupply (Q : X → X → Prop) (e o n p z : X) : Prop :=
  ∃ k a h b, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧
    rpow_at Q e o p k a ∧ DivisorRead Q e o a h b ∧ CountDvd Q e o z b

/-- Removing a power of a different prime leaves the same multiplicity,
    so the same power and the same reading still witness the contribution. -/
theorem op_supply_leave (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (am : am_mul Q e o a m n)
    (base : DivisorRead Q e o m j u) (qn : OPSupply Q e o n q z)
    (qp : ¬ SameRow Q q p) : OPSupply Q e o m q z := by
  obtain ⟨l,r,i,v,hq,tl,qr,last,zv⟩ := qn
  obtain ⟨g,tg⟩ := tally_exists w (hit_weight w q) (count_read_counts w base.2).1 base.1
  have missing := (multiplicity_power w hp pow q).2 (fun pq => qp (am_rev pq))
  have full := tally_product w missing tg am
    (((an_group w).reversible.toProbeSum.zero (ra_origin w) g).1)
  have gl := tally_unique w (hit_weight w q) full tl
  exact ⟨l,r,i,v,hq,tally_move w tg am_refl gl,qr,last,zv⟩

/-- Restoring the removed power preserves this contribution as well. -/
theorem op_supply_lift (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (am : am_mul Q e o a m n)
    (supply : OPSupply Q e o m q z) (pq : ¬ SameRow Q p q) :
    OPSupply Q e o n q z := by
  obtain ⟨l,r,i,v,hq,tl,qr,last,zv⟩ := supply
  have missing := (multiplicity_power w hp pow q).2 pq
  have full := tally_product w missing tl am
    (((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1)
  exact ⟨l,r,i,v,hq,full,qr,last,zv⟩

/-- Split the actual reading at the contributing prime. Uniqueness of
    the tally fixes the power, and uniqueness of the scan fixes its sum. -/
theorem op_supply_split (w : rw_marked Q e o f M D P) (read : DivisorRead Q e o n c s)
    (supply : OPSupply Q e o n p x) :
    ∃ k a m b j u, CountPrime Q e o p ∧ rpow_at Q e o p k a ∧ am_mul Q e o a m n ∧
      DivisorRead Q e o m j u ∧ CountDvd Q e o x b ∧ am_mul Q e o b u s := by
  obtain ⟨l,r,i,v,hp,tl,pr,last,xv⟩ := supply
  obtain ⟨k,a,m,h,b,j,u,tk,pow,am,_,power,base,_,bu⟩ := op_split_read w hp read
  have lk := tally_unique w (hit_weight w p) tl tk
  have vb := (divisor_read_unique w last power (rpow_congr w pr pow am_refl lk)).2
  exact ⟨k,a,m,b,j,u,hp,pow,am,base,cd_move w xv am_refl vb,bu⟩

/-- Distinct contributing primes give separate factors in the product
    of the readings. The two divisors they supply may coincide. -/
theorem op_supply_pair (w : rw_marked Q e o f M D P) (read : DivisorRead Q e o n c s)
    (left : OPSupply Q e o n p x) (right : OPSupply Q e o n q y)
    (pq : ¬ SameRow Q p q) (uv : am_mul Q e o x y v) : CountDvd Q e o v s := by
  obtain ⟨k,a,m,b,j,u,hp,pow,am,base,⟨g,hg,xg⟩,bu⟩ := op_supply_split w read left
  obtain ⟨l,r,i,t,hq,tl,qr,last,yt⟩ :=
    op_supply_leave w hp pow am base right (fun qp => pq (am_rev qp))
  obtain ⟨h,hh,yh⟩ := op_donor_return w base hq tl qr last yt
  obtain ⟨z,hz,gh⟩ := cd_mul w hg hh
  exact ⟨z,hz,aq_quad w xg yh uv gh bu⟩

/-- Remove the last prime power and combine the first two contributions
    in the remaining reading before restoring the third factor. -/
theorem op_supply_triple (w : rw_marked Q e o f M D P) (read : DivisorRead Q e o n c s)
    (left : OPSupply Q e o n p x) (right : OPSupply Q e o n q y) (last : OPSupply Q e o n r z)
    (pq : ¬ SameRow Q p q) (pr : ¬ SameRow Q p r) (qr : ¬ SameRow Q q r)
    (xy : am_mul Q e o x y u) (uz : am_mul Q e o u z v) : CountDvd Q e o v s := by
  obtain ⟨k,a,m,b,j,t,hr,pow,am,base,⟨g,hg,zg⟩,bt⟩ := op_supply_split w read last
  have first := op_supply_leave w hr pow am base left pr
  have second := op_supply_leave w hr pow am base right qr
  obtain ⟨h,hh,uh⟩ := op_supply_pair w base first second pq xy
  obtain ⟨i,hi,hg'⟩ := cd_mul w hh hg
  have tb := aq_comm w bt (cd_axis w (count_read_counts w base.2).2.2)
  exact ⟨i,hi,aq_quad w uh zg uz hg' tb⟩

#print axioms OPSupply
#print axioms op_supply_leave
#print axioms op_supply_lift
#print axioms op_supply_split
#print axioms op_supply_pair
#print axioms op_supply_triple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
