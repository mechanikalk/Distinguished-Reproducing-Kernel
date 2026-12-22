import OPOrbitRatio

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Put U=qY and h=q−1. The exact reading gives hr+1=U.
    Also q divides r−1 and Y divides p+1, so the return
    r + rA ≡ 2 holds modulo the full U. Multiplication by
    h and addition of one give (hr)A ≡ h+q modulo U. -/
theorem op_orbit_unit_step {A Y U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A i p)
    (pe : IntrinsicSum Q p e n) (zz : IntrinsicSum Q z z n)
    (full : rpow_at Q e o q j Y) (scan : DivisorRead Q e o Y l b)
    (eq : SameRow Q b r) (yz : CountDvd Q e o Y z)
    (nj : ¬ SameRow Q j o) (qy : am_mul Q e o q Y U) :
    ∃ h x v t, rc_count Q e o h ∧ IntrinsicSum Q h e q ∧ am_mul Q e o h r x ∧
      IntrinsicSum Q x e U ∧ am_mul Q e o x A v ∧ IntrinsicSum Q h q t ∧
      CongruentCount Q e o U v t := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have hY := (count_read_counts w scan.2).1
  have hU := count_mul w hq.1 hY qy
  have nU := aq_live w qy hq.2.1 scan.1
  obtain ⟨h,hh,he⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨x,_,xr⟩ := cd_mul w hh hr.1
  have xe := op_geometric w hq full scan he qy (am_move w xr am_refl (am_rev eq) am_refl)
  obtain ⟨g,hg,ge⟩ := (rc_cases hr.1).resolve_left hr.2.1
  obtain ⟨a,ha,qa,_⟩ := op_sum_predecessor w hq full scan nj eq ge
  obtain ⟨hA,_,hp⟩ := count_read_counts w first.2
  obtain ⟨B,hB,ra⟩ := cd_mul w hr.1 hA
  obtain ⟨c,rb⟩ := plus r B
  have dc : CongruentCount Q e o U d c := by
    obtain ⟨u,_,gp⟩ := cd_mul w hg hp
    obtain ⟨s,_,gn⟩ := cd_mul w hg (rc_succ hp pe)
    have ue := op_geometric w hr pow first ge ra gp
    have ug := ag_distrib w pe gp (am_one_right w (cd_axis w hg)) gn
    obtain ⟨y,ru⟩ := plus r u
    have se := bezout_translate w ge ug (an_swap w ru)
    have ye := bezout_translate w ue ru rb
    have ds := an_swap w (az_rotate w se two ye)
    obtain ⟨v,hv,uv⟩ := op_pair_dvd w hY (rc_succ hp pe) ⟨a,ha,qa⟩ (cd_add w yz yz zz) qy gn
    exact residue_add_multiple w hd hU nU hv uv ds
  obtain ⟨s,_,hd'⟩ := cd_mul w hh hd
  obtain ⟨v,hv,hb⟩ := cd_mul w hh hB
  obtain ⟨u,_,hc⟩ := cd_mul w hh (count_add w hr.1 hB rb)
  obtain ⟨t,se⟩ := plus s e
  obtain ⟨y,ue⟩ := plus u e
  have st := (ri_double w two).mp (aq_comm w hd' (cd_axis w hd))
  have ht := az_rotate w st he se
  have su := residue_mul_right w hU nU dc hh
    (aq_comm w hd' (cd_axis w hd)) (aq_comm w hc (cd_axis w (count_add w hr.1 hB rb)))
  have ty := residue_add_right w hU nU su one se ue
  have vu := az_rotate w (an_swap w (ag_distrib w rb xr hb hc)) xe ue
  have vy := residue_add_multiple w hv hU nU one (am_one_right w (cd_axis w hU)) vu
  exact ⟨h,x,v,t,hh,he,xr,xe,am_compose w xr ra hb,ht,residue_trans w hU vy (residue_symm ty)⟩

#print axioms op_orbit_unit_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
