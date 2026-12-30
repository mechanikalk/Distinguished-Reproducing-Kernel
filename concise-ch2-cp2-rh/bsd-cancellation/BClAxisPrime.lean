import BObReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Either every prime step preserves the unit residue, or the offending
    step supplies a prime whose predecessor misses the modulus. -/
theorem bcl_axis_factor (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) :
    CongruentCount Q e o v x e ∨
    ∃ p d, CountPrime Q e o p ∧ CountDvd Q e o p x ∧ rc_count Q e o d ∧
      IntrinsicSum Q d e p ∧ ¬ CountDvd Q e o v d := by
  refine count_prime_induction w hx nx (fun n => CongruentCount Q e o v n e ∨
    ∃ p d, CountPrime Q e o p ∧ CountDvd Q e o p n ∧ rc_count Q e o d ∧
      IntrinsicSum Q d e p ∧ ¬ CountDvd Q e o v d)
    (fun _ ne => .inl (residue_symm (residue_of_row w hv nv (count_one w) (am_rev ne)))) ?_
  intro p a b hp ha _ old pa
  rcases old with ae|⟨q,d,hq,qa,hd,dq,vd⟩
  · obtain ⟨d,hd,dp⟩ := (rc_cases hp.1).resolve_left hp.2.1
    rcases cd_decide w hv hd with ⟨k,hk,vk⟩|miss
    · have ep := residue_add_multiple w (count_one w) hv nv hk vk (an_swap w dp)
      exact .inl (residue_mul w hv nv (residue_symm ep) ae pa am_one_left)
    exact .inr ⟨p,d,hp,⟨a,ha,pa⟩,hd,dp,miss⟩
  exact .inr ⟨q,d,hq,cd_trans w qa ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩,hd,dq,vd⟩

/-- The predecessor of three times the clearing count has residue two.
    Its selected prime misses both factors of the clearing count. -/
theorem bcl_axis_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p d, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
      ¬ CountDvd Q e o p v ∧ rc_count Q e o d ∧ IntrinsicSum Q d e p ∧
      ¬ CountDvd Q e o v d := by
  have hu := rc_succ (count_one w) two
  have hv := rc_succ hu three
  have nv := roc_live w hu three
  obtain ⟨m,hm,prod⟩ := cd_mul w hh ht
  obtain ⟨a,ha,am⟩ := (rc_cases hm).resolve_left (aq_live w prod nh nt)
  obtain ⟨b,hb,va⟩ := cd_mul w hv ha
  obtain ⟨c,_,vm⟩ := cd_mul w hv hm
  obtain ⟨x,bx⟩ := (an_group w).reversible.toProbeSum.total b u
  have hx := count_add w hb hu bx
  have xc := defect_assoc w bx three (ag_distrib w am va (am_one_right w (cd_axis w hv)) vm)
  have nx := fun xo => ri_two_live w two (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w hu) ((ag_rows w am_refl am_refl xo).mp bx)).2
  rcases bcl_axis_factor w hv nv hx nx with xe|⟨p,d,hp,px,hd,dp,vd⟩
  · have ux := residue_add_multiple w hu hv nv ha va (an_swap w bx)
    have ue := residue_small_eq w hv hu (count_one w) ⟨e,count_one w,am_one_live w,three⟩
      ⟨u,hu,ri_two_live w two,an_swap w three⟩ (residue_trans w hv ux xe)
    exact (am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ue)).elim
  have pc : ¬ CountDvd Q e o p c := by
    intro div
    obtain ⟨k,hk,pk⟩ := cd_diff w hp.1 (count_one w) px div xc
    exact hp.2.2.1 (factor_one w hp.1 hk pk).1
  have pm : ¬ CountDvd Q e o p m := fun div =>
    pc (cd_trans w div ⟨v,hv,aq_comm w vm (cd_axis w hm)⟩)
  exact ⟨p,d,hp,fun div => pm (cd_trans w div ⟨h,hh,aq_comm w prod (cd_axis w ht)⟩),
    fun div => pm (cd_trans w div ⟨t,ht,prod⟩),
    fun div => pc (cd_trans w div ⟨m,hm,vm⟩),hd,dp,vd⟩

#print axioms bcl_axis_factor
#print axioms bcl_axis_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
