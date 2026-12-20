import OPDonorSmall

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

/-- Read the complete power responsible for p inside m. We get
    p < v or both multipliers reduce to the two actual smaller scans. -/
theorem op_cycle_source (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (base : DivisorRead Q e o m c s) (odd : ¬ CountDvd Q e o d m)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v)
    (pv : am_mul Q e o p v s) (pe : IntrinsicSum Q p e q)
    (hy : rc_count Q e o y) (dy : am_mul Q e o d y q) (yv : am_mul Q e o y v m) :
    Smaller Q e o p v ∨
    ∃ r k a h b x j u, CountPrime Q e o r ∧ CountDvd Q e o r m ∧
      rpow_at Q e o r k a ∧ DivisorRead Q e o a h b ∧ SameRow Q b p ∧
      DivisorRead Q e o x j u ∧ SameRow Q u a ∧ IntrinsicSum Q x x q ∧
      am_mul Q e o a x m ∧ SameRow Q a v := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have nv : ¬ SameRow Q v o := fun vo => base.1 ((am_zero w yv).mpr (.inr vo))
  have ov : ¬ CountDvd Q e o d v := fun dv => odd (cd_trans w dv
    ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩)
  obtain ⟨r,t,l,i,g,hr,rm,_,rt,rl,read,pg⟩ := op_donor w base hp ⟨v,hv,pv⟩
  obtain ⟨k,a,x,h,b,j,u,rk,pow,ax,_,power,second,_,bu⟩ := op_split_read w hr base
  have la := rpow_congr w rl pow am_refl (tally_unique w (hit_weight w r) rt rk)
  have gb := (divisor_read_unique w read power la).2
  obtain ⟨f',hf,pf⟩ := cd_move w pg am_refl gb
  have hu := (count_read_counts w second.2).2.2
  have div := op_unscale w hp.2.1 hf pf pv ⟨u,hu,bu⟩
  have of' : ¬ CountDvd Q e o d f' := fun df => ov (cd_trans w df div)
  obtain ⟨z,mm⟩ := plus m m
  have dm := (ri_double w two).mpr mm
  have qv := am_compose w dy yv dm
  have ha := (count_read_counts w power.2).1
  have hx := (count_read_counts w second.2).1
  obtain ⟨n,_,fv⟩ := cd_mul w hf hv
  obtain ⟨b',aa⟩ := plus a a
  have am : CountDvd Q e o a m := ⟨x,hx,ax⟩
  rcases op_donor_sharp w two hr (fun dr => odd (cd_trans w dr rm)) pow power
      hp hf pf hv nv div pe qv (cd_add w am am mm) fv of' aa with low|⟨fe,av⟩
  · exact .inl (op_donor_light w two hr pow power hp hf pf hv fv aa low)
  have bp := am_congr w pf (am_one_right w (cd_axis w hp.1)) am_refl fe
  have uv := (am_cancel w hp.2.1 (am_move w bu bp am_refl am_refl) pv).mpr am_refl
  have xy := (am_cancel w nv (am_move w ax av am_refl am_refl)
    (aq_comm w yv (cd_axis w hv))).mpr am_refl
  have xx := (ag_rows w xy xy am_refl).mpr ((ri_double w two).mp dy)
  exact .inr ⟨r,k,a,h,b,x,j,u,hr,rm,pow,power,bp,second,am_trans uv (am_rev av),xx,ax,av⟩

#print axioms op_cycle_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
