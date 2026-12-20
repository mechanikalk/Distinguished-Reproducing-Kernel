import OPLowerBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The multiplier p+2 misses the only prime of p². Match its
    multiple to a lifted root while making h a multiple of every
    smaller prime. The resulting h can exceed any given count. -/
theorem op_loose_root (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (root : TurnRoot Q e o p) (pp : am_mul Q e o p p q)
    (pd : IntrinsicSum Q p d g) (hm : rc_count Q e o m) :
    ∃ h z a b, rc_count Q e o h ∧ Smaller Q e o m h ∧ am_mul Q e o g h z ∧
      am_mul Q e o z z a ∧ IntrinsicSum Q a e b ∧ CountDvd Q e o q b ∧
      ∀ r, CountPrime Q e o r → Smaller Q e o r p → CountDvd Q e o r h := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have hg := count_add w hp.1 hd pd
  have hq := count_mul w hp.1 hp.1 pp
  have nq := aq_live w pp hp.2.1 hp.2.1
  have same : ∀ r, CountPrime Q e o r → CountDvd Q e o r q → SameRow Q p r := by
    intro r hr rq
    have rp : CountDvd Q e o r p :=
      (count_euclid w hr hp.1 hp.1 pp rq).elim (fun hit => hit) (fun hit => hit)
    obtain ⟨i,hi,ri⟩ := rp
    have ie := (hp.2.2.2 r i hr.1 hi ri).resolve_left hr.2.2.1
    exact am_congr w ri (am_one_right w (cd_axis w hr.1)) am_refl ie
  have cop : CountCoprime Q e o g q := by
    intro c hc cg cq
    apply (hs_row_cases w c e).resolve_right
    intro ne
    have nc : ¬ SameRow Q c o := by
      obtain ⟨_,_,prod⟩ := cq
      exact fun co => nq ((am_zero w prod).mpr (.inl co))
    obtain ⟨r,hr,rc⟩ := count_prime_factor w hc nc ne
    have pr := same r hr (cd_trans w rc cq)
    have pg := cd_move w (cd_trans w rc cg) (am_rev pr) am_refl
    obtain ⟨i,hi,pi⟩ := cd_diff w hp.1 hd (cd_self w hp.1) pg pd
    have ie := (factor_two w hp.1 hi two pi).resolve_left hp.2.2.1
    have dp := am_congr w pi (am_one_right w (cd_axis w hp.1)) am_refl ie
    exact odd (cd_move w (cd_self w hd) am_refl dp)
  obtain ⟨y,c,s,hy,yy,ce,qs⟩ := op_square_root_lift w two hp odd root pp
  obtain ⟨v,_,vy,k,hk,gk⟩ := crt_term w hq hg nq cop hy
  obtain ⟨j,mp⟩ := plus m p
  obtain ⟨h,hh,_,jh,matchK,all⟩ := op_match w hq nq (count_add w hm hp.1 mp) hk
  have mh := (op_bound w hh hm).resolve_left (fun hle =>
    read_no_back w jh (within_trans w hle ⟨p,hp.1,mp⟩))
  obtain ⟨z,hz,gh⟩ := cd_mul w hg hh
  have zv := residue_mul_right w hq nq matchK hg (aq_comm w gh (cd_axis w hh))
    (aq_comm w gk (cd_axis w hk))
  have zy := residue_trans w hq zv vy
  obtain ⟨a,_,zz⟩ := cd_mul w hz hz
  obtain ⟨b,ae⟩ := plus a e
  have bs := residue_add_right w hq nq (residue_mul w hq nq zy zy zz yy) one ae ce
  refine ⟨h,z,a,b,hh,mh,gh,zz,ae,residue_dvd_transport w hq (residue_symm bs) qs,?_⟩
  intro r hr rp
  obtain ⟨i,hi,_,ri⟩ := id rp
  apply all r hr (within_trans w (show Within Q e o r p from ⟨i,hi,ri⟩) ⟨m,hm,an_swap w mp⟩)
  intro rq
  exact read_no_back w rp ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (same r hr rq)⟩

#print axioms op_loose_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
