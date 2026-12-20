import OPLongExact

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

/-- At a prime divisor of an odd perfect endpoint, the two
    coefficients are fixed by the scan at the sixth power of
    three. In integer labels the result is 546p³ < 1093n. -/
theorem op_prime_narrow (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b) :
    ∃ i v j y g h u z, IntrinsicSum Q t t i ∧ rpow_at Q e o t i v ∧
      DivisorRead Q e o v j y ∧ rc_count Q e o g ∧ IntrinsicSum Q g g h ∧
      IntrinsicSum Q h e y ∧ am_mul Q e o g b u ∧ am_mul Q e o y n z ∧ Smaller Q e o u z := by
  obtain ⟨i,v,j,y,g,h,six,sixth,base,hg,ng,gg,he⟩ := op_scale_witness w two three
  have hh := count_add w hg hg gg
  have hy := rc_succ hh he
  have hb := count_mul w (count_mul w hp.1 hp.1 pp) hp.1 ap
  obtain ⟨hn,_,hs⟩ := count_read_counts w read.2
  obtain ⟨u,hu,gb⟩ := cd_mul w hg hb
  obtain ⟨z,hz,yn⟩ := cd_mul w hy hn
  refine ⟨i,v,j,y,g,h,u,z,six,sixth,base,hg,gg,he,gb,yn,?_⟩
  rcases op_bound w hs hb with sb|bs
  · obtain ⟨r,k,A,f',B,x,c',U,q,m,hr,pow,first,bp,second,_,pe,xx,ax,pm,pair⟩ :=
      op_cube_two w two three four read odd perfect hp pn pp ap sb
    have ha := (count_read_counts w first.2).1
    have hx := (count_read_counts w second.2).1
    have hm := count_mul w ha hx ax
    have mn : CountDvd Q e o m n := ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
    have nk : ¬ SameRow Q k o := by
      intro ko
      have ae := rpow_congr w pow (rpow_zero (cd_axis w hr.1)) am_refl ko
      exact hp.2.2.1 (am_trans (am_rev bp) (divisor_read_unique w first (readings_unit w).1 ae).2)
    have ra := (multiplicity_support w hr ((multiplicity_power w hr pow r).1 am_refl)).mpr nk
    have ord : ¬ CountDvd Q e o d r := fun dr =>
      odd (cd_trans w (cd_trans w (cd_trans w dr ra) ⟨x,hx,ax⟩) mn)
    have ox : ¬ CountDvd Q e o d x := fun dx =>
      odd (cd_trans w (cd_trans w dx ⟨A,ha,aq_comm w ax (cd_axis w hx)⟩) mn)
    have yr := op_cycle_floor w two three four six hr ox ord pair sixth base
    obtain ⟨s',_,hp'⟩ := cd_mul w hh hp.1
    obtain ⟨t',_,ya⟩ := cd_mul w hy ha
    have bound := op_scan_ceiling w hr pow first hh he yr
      (am_move w hp' am_refl (am_rev bp) am_refl) ya
    exact op_cycle_scale w hg gg he hp ha hx pe xx ax pm hp' ya bound pp ap gb yn
  obtain ⟨j',_,gn⟩ := cd_mul w hg hn
  obtain ⟨v',_,hn'⟩ := cd_mul w hh hn
  obtain ⟨g',_,gs⟩ := cd_mul w hg hs
  have eq := (an_group w).single (ag_distrib w perfect gn gn gs)
    (ad_right w (an_group w) gg gn gn hn')
  have uv := op_growth_three_scale w hg ng bs gb (am_move w gs am_refl am_refl eq)
  have vn := ad_right w (an_group w) he hn' am_one_left yn
  exact (op_bound w hz hu).resolve_left (fun zu => read_no_back w uv (within_trans w ⟨n,hn,vn⟩ zu))

#print axioms op_prime_narrow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
