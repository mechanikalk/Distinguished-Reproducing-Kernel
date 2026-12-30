import BYmControl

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- For one precision a small reading can be chosen independently at
    each endpoint, within the original i-column allowance. -/
def BYmFit (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (i j b : X) : Prop :=
  ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BOTotal Q e o G n x →
    ∃ v t, BYmError Q e o G i n t ∧ IntrinsicSum Q v t x ∧ BEBox Q e o j e n v

/-- Bound all earlier endpoints using the same fixed precision. -/
theorem bym_start (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hi : rc_count Q e o i) (hm : rc_count Q e o m)
    (two : IntrinsicSum Q e e p) (pm : am_mul Q e o p m j)
    (hb : rc_count Q e o b) (late : BYmFit Q e o G i j b) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
      BOTotal Q e o G n x → BEBox Q e o m k n x := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hj := count_mul w hp hm pm
  obtain ⟨a,ha,control⟩ := bym_control w hi hp np
  obtain ⟨h,hh,both⟩ := bb_middle_after w hb ha
  obtain ⟨c,hc,early⟩ := byl_initial w data hm hh
  obtain ⟨k,ck⟩ := plus c e
  have hk := rc_succ hc ck
  have nk := roc_live w hc ck
  obtain ⟨l₁,kl⟩ := plus k e
  obtain ⟨g₁,_,pk⟩ := cd_mul w hp hk
  have lg := bds_harmonic_add w (bo_inside w) (be_pos w hk nk) kl
    (ad_right w (an_group w) two am_one_left am_one_left pk)
  refine ⟨k,hk,nk,?_⟩
  intro t x ht nt hit
  refine rc_induct ht (fun l => ∀ n u, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n l →
    BOTotal Q e o G n u → BEBox Q e o m k n u) ?_ ?_ t x ht nt (bo_inside w) hit
  · rintro l lo n u hn nn ⟨d,hd,nd⟩ _
    exact (nn (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl lo).mp nd)).1).elim
  intro l r _ ih lr n u hn nn nr obs
  obtain ⟨g,hg,ng|bg⟩ := rc_distance w hn hh
  · obtain ⟨y,mu,_⟩ := am_total w (cd_axis w hm) u
    obtain ⟨q,hq,sq⟩ := cd_mul w hn hn
    obtain ⟨v,_,kq⟩ := cd_mul w hk hq
    have kv := be_mono w hk (be_pos w hq (aq_live w sq nn nn)) (am_one_right w (cd_axis w hk)) kq
    exact ⟨y,q,v,mu,sq,kq,be_extent w (within_trans w ⟨e,count_one w,ck⟩ kv)
      (early n u hn nn ⟨g,hg,ng⟩ obs y mu)⟩
  obtain ⟨bn,an,_⟩ := both n ⟨g,hg,bg⟩
  obtain ⟨v,t,err,vt,fit⟩ := late n u hn nn bn obs
  have bound : BEBox Q e o j k n t := by
    refine control G data n m k j t hn nn an hm hk pm ?_ err
    rintro d y hd nd ⟨q,hq,nq,dq⟩ read
    obtain ⟨s,hs,se⟩ := (rc_cases hq).resolve_left nq
    obtain ⟨z,ds⟩ := plus d s
    have dl := within_trans w (show Within Q e o d z from ⟨s,hs,ds⟩)
      (be_skip w (defect_assoc w ds se dq) lr nr)
    exact ih d y hd nd dl read
  exact be_reduce w hp np hm hk hn (bo_signed w (bo_sum_data w data) obs) pm pk
    (be_more w hn lg (be_add w hj hk (count_one w) bound fit (an_swap w vt) kl))

#print axioms BYmFit
#print axioms bym_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
