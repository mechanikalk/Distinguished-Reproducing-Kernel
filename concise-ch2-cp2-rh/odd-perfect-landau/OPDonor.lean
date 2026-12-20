import OPHistory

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

/-- A prime in the sum occurs in the reading of a full prime power
    of the endpoint. The prime of that power is distinct from it. -/
theorem op_donor (w : rw_marked Q e o f M D P) (read : DivisorRead Q e o n c s)
    (hq : CountPrime Q e o q) (qs : CountDvd Q e o q s) :
    ∃ p k a h b, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ (¬ SameRow Q p q) ∧
      CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k a ∧
      DivisorRead Q e o a h b ∧ CountDvd Q e o q b := by
  refine row_count_descent w (fun x => ∀ i r, DivisorRead Q e o x i r → CountDvd Q e o q r →
    ∃ p k a h b, CountPrime Q e o p ∧ CountDvd Q e o p x ∧ (¬ SameRow Q p q) ∧
      CountMultiplicity Q e o p x k ∧ rpow_at Q e o p k a ∧
      DivisorRead Q e o a h b ∧ CountDvd Q e o q b)
    ?_ (count_read_counts w read.2).1 c s read qs
  intro x hx ih i r scan qr
  have ne : ¬ SameRow Q x e := by
    intro xe
    have re := (divisor_read_unique w scan (readings_unit w).1 xe).2
    obtain ⟨u,hu,qu⟩ := cd_move w qr am_refl re
    exact hq.2.2.1 (factor_one w hq.1 hu qu).1
  obtain ⟨p,hp,px⟩ := count_prime_factor w hx scan.1 ne
  obtain ⟨k,a,m,h,b,j,u,tk,pow,am,free,power,base,nb,bu⟩ := op_split_read w hp scan
  have hb := (count_read_counts w power.2).2.2
  have hu := (count_read_counts w base.2).2.2
  rcases count_euclid w hq hb hu bu qr with qb|qu
  · exact ⟨p,k,a,h,b,hp,px,fun pq => nb (cd_move w qb (am_rev pq) am_refl),tk,pow,power,qb⟩
  have hm := (count_read_counts w base.2).1
  have ha := (count_read_counts w power.2).1
  have nae : ¬ SameRow Q a e := fun ae =>
    free (cd_move w px am_refl (am_congr w am am_one_left ae am_refl))
  have ma := aq_comm w am (cd_axis w hm)
  have drop := cd_drop w hm ha scan.1 ma nae
  obtain ⟨t,l,z,g,v,ht,tm,tq,tl,pz,other,qv⟩ := ih m hm drop j u base qu
  have pt : ¬ SameRow Q p t := fun same => free (cd_move w tm (am_rev same) am_refl)
  have missing := (multiplicity_power w hp pow t).2 pt
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1
  exact ⟨t,l,z,g,v,ht,cd_trans w tm ⟨a,ha,ma⟩,tq,tally_product w missing tl am zero,
    pz,other,qv⟩

/-- The same multiplicity fixes the power and its reading up to rows.
    Any divisor of that reading therefore divides the full sum. -/
theorem op_donor_return (w : rw_marked Q e o f M D P) (read : DivisorRead Q e o n c s)
    (hp : CountPrime Q e o p) (tk : CountMultiplicity Q e o p n k)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (qb : CountDvd Q e o q b) : CountDvd Q e o q s := by
  obtain ⟨l,z,m,i,v,j,u,tl,pz,_,_,other,base,_,vu⟩ := op_split_read w hp read
  have kl := tally_unique w (hit_weight w p) tk tl
  have az := rpow_congr w pow pz am_refl kl
  have bv := (divisor_read_unique w power other az).2
  exact cd_trans w (cd_move w qb am_refl bv) ⟨u,(count_read_counts w base.2).2.2,vu⟩

#print axioms op_donor
#print axioms op_donor_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
