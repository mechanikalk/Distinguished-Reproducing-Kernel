import BNpPowerRows

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f n t x y z : X}

/-- Descending through a nonnegative block preserves a negative reading
    on the remainder. When returning, attach that block to the cofactor:
    its prime was absent from the remainder, so the chosen power stays full. -/
theorem bnp_power_pick (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : F n x) (neg : Smaller Q e o x o) :
    ∃ p k d m y, BXBlock Q e o p k d m n ∧ F d y ∧ Smaller Q e o y o := by
  have sign : ∀ u, Whole Q e o u → rc_count Q e o u ∨ Smaller Q e o u o := by
    rintro u (hu|⟨v,hv,vu⟩)
    · exact .inl hu
    rcases hs_row_cases w v o with vo|nv
    · exact .inl (rc_null ((rc_add_zero w vo).mp (an_swap w vu)))
    exact .inr ⟨v,hv,nv,an_swap w vu⟩
  refine row_count_descent w (fun n => ∀ x, ¬ SameRow Q n o → F n x →
    Smaller Q e o x o → ∃ p k d m y, BXBlock Q e o p k d m n ∧ F d y ∧ Smaller Q e o y o)
    ?_ hn x nn read neg
  intro n hn ih x nn read neg
  have bad : ¬ rc_count Q e o x := fun hx => read_no_back w neg
    ⟨x,hx,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩
  have ne : ¬ SameRow Q n e := fun eq => bad (count_move w (count_one w)
    (data.2.2 e n e x (count_one w) (am_one_live w) (am_rev eq) one read))
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  obtain ⟨k,d,m,block⟩ := bx_block_exists w hn nn hp pn
  obtain ⟨hd,nd,_,_,_,_,_,drop⟩ := bx_block_info w block
  obtain ⟨u,du⟩ := data.1 d hd nd
  rcases sign u (data.2.1 d u hd nd du) with hu|nu
  · obtain ⟨_,_,pow,hm,pm,dm⟩ := block
    have nm := fun mo => pm (cd_zero w hp.1 mo)
    obtain ⟨v,mv⟩ := data.1 m hm nm
    have uv := fac p k d m n u v x hp pow hm pm dm du mv read
    have nv := (sign v (data.2.1 m v hm nm mv)).resolve_left (fun hv => bad (count_mul w hu hv uv))
    obtain ⟨q,j,b,i,y,old,by',ny⟩ := ih m hm drop v nm mv nv
    obtain ⟨_,_,_,_,_,qb,_⟩ := bx_block_info w old
    obtain ⟨hq,nj,qj,hi,qi,bi⟩ := old
    have qm := cd_trans w qb (show CountDvd Q e o b m from ⟨i,hi,bi⟩)
    have miss : ¬ CountDvd Q e o q d := fun qd =>
      pm (cd_move w qm (am_rev (bnp_power_prime w hp pow hq qd)) am_refl)
    obtain ⟨l,hl,di⟩ := cd_mul w hd hi
    have ql : ¬ CountDvd Q e o q l := fun hit =>
      qi ((count_euclid w hq hd hi di hit).resolve_left miss)
    exact ⟨q,j,b,l,y,⟨hq,nj,qj,hl,ql,packet_commute w di bi dm⟩,by',ny⟩
  exact ⟨p,k,d,m,u,block,du,nu⟩

/-- If both the product and the chosen factor are negative, their
    complementary reading is a count. -/
theorem bnp_power_tail (w : rw_marked Q e o f M D P)
    (neg : Smaller Q e o x o) (ny : Smaller Q e o y o) (hz : Whole Q e o z)
    (yz : am_mul Q e o y z x) : rc_count Q e o z := by
  rcases hz with hz|⟨b,hb,bz⟩
  · exact hz
  obtain ⟨a,ha,_,ya⟩ := ny
  obtain ⟨u,az,_⟩ := am_total w (cd_axis w ha) z
  obtain ⟨v,hv,ab⟩ := cd_mul w ha hb
  have xu := ad_right w (an_group w) ya yz az am_zero_left
  have vu := ag_distrib w bz ab az (am_zero_right w (cd_axis w ha))
  have vx := (an_group w).cancel (an_swap w vu) (an_swap w xu) am_refl
  exact (read_no_back w neg ⟨x,count_move w hv vx,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩).elim

/-- A negative reading splits exactly on the same surviving row.
    Both factors still avoid the removed primes. -/
theorem bnp_exact (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : BSpRough Q e o t F n x) (neg : Smaller Q e o x o) :
    ∃ d m y z, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ rc_count Q e o m ∧
      ¬ SameRow Q m o ∧ am_mul Q e o d m n ∧ BNpPower Q e o d ∧
      BSpRough Q e o t F d y ∧ Smaller Q e o y o ∧ BSpRough Q e o t F m z ∧
      rc_count Q e o z ∧ am_mul Q e o y z x := by
  rcases read with ⟨_,xo⟩|⟨keep,nx⟩
  · exact (read_no_back w neg ⟨x,rc_null xo,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩).elim
  obtain ⟨p,k,d,m,y,block,dy,ny⟩ := bnp_power_pick w data one fac hn nn nx neg
  obtain ⟨hd,nd,_⟩ := bx_block_info w block
  obtain ⟨hp,nk,pow,hm,pm,dm⟩ := block
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  have kd : BSpAvoid Q e o t d := fun q hq qd => keep q hq (cd_trans w qd ⟨m,hm,dm⟩)
  have km : BSpAvoid Q e o t m := fun q hq qm =>
    keep q hq (cd_trans w qm ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩)
  obtain ⟨z,rz⟩ := (bsp_rough_data w data ht nt).1 m hm nm
  have mz := (rz.resolve_left (fun miss => miss.1 km)).2
  have yz := fac p k d m n y z x hp pow hm pm dm dy mz nx
  exact ⟨d,m,y,z,hd,nd,hm,nm,dm,⟨p,k,hp,pow,nk⟩,.inr ⟨kd,dy⟩,ny,rz,
    bnp_power_tail w neg ny (data.2.1 m z hm nm mz) yz,yz⟩

#print axioms bnp_power_pick
#print axioms bnp_power_tail
#print axioms bnp_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
