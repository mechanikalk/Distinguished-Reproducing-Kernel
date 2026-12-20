import OPRatioGCD

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The final hit of the divisor scan leaves a scaled gap g.
    Compare the two expansions of p·z. Cancelling (p−1)·z
    forces the same gap to satisfy p·g + v = z. -/
theorem op_ratio_gap (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (av : am_mul Q e o a v u) (bv : am_mul Q e o b v z) :
    ∃ g, rc_count Q e o g ∧ IntrinsicSum Q u g z ∧
      ∃ x, am_mul Q e o p g x ∧ IntrinsicSum Q x v z := by
  have law := an_group w
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨c,d,t,_,prev,_,hit⟩ := (count_read_cases power.2).resolve_left
    (fun start => power.1 start.1)
  have ta : IntrinsicSum Q t a b := by
    rcases hit with ⟨_,_,ta⟩|⟨miss,_⟩
    · exact ta
    exact (miss (cd_self w ha)).elim
  obtain ⟨g,hg,tv⟩ := cd_mul w (count_read_counts w prev).2.2 hv
  have ug := ad_right w law (an_swap w ta) av tv bv
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨r,hr,mb⟩ := cd_mul w hm hb
  obtain ⟨l,_,pa⟩ := cd_mul w hp.1 ha
  have re := op_geometric w hp pow power me pa mb
  obtain ⟨i,_,rv⟩ := cd_mul w hr hv
  obtain ⟨j,_,pu⟩ := cd_mul w hp.1 hu
  have iv := ad_right w law re rv am_one_left (am_compose w pa av pu)
  obtain ⟨x,_,pg⟩ := cd_mul w hp.1 hg
  obtain ⟨y,_,pz⟩ := cd_mul w hp.1 (count_mul w hb hv bv)
  have iz := ad_right w law me (op_reassociate w mb bv rv) am_one_left pz
  have jx := ag_distrib w ug pu pg pz
  obtain ⟨n,vx⟩ := law.reversible.toProbeSum.total v x
  have nz := law.cancel (az_rotate w iv vx jx) iz am_refl
  exact ⟨g,hg,ug,x,pg,(ag_rows w am_refl am_refl nz).mp (an_swap w vx)⟩

#print axioms op_ratio_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
