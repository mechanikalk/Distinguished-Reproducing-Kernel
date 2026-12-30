import BYlStep
import BDsSide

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

/-- A single exceptional allowance covers every earlier total up to b. -/
theorem byl_initial (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b) :
    ∃ c, rc_count Q e o c ∧ ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i b →
      BOTotal Q e o F i u → ∀ y, am_mul Q e o m u y → Box Q e o y c := by
  obtain ⟨d,hd,cap⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) hb
  obtain ⟨c,hc,md⟩ := cd_mul w hm hd
  exact ⟨c,hc,fun i u hi ni ib obs _ mu =>
    bq_box_mul w (be_self w hm) (cap i u hi ni ib obs) mu md⟩

/-- Induct on the endpoint. A finite prefix and a bound on the retained
    terms suffice to give one bound on every original total. -/
theorem byl_start (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p a)
    (am : am_mul Q e o a m j) (hb : rc_count Q e o b)
    (late : ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlAt Q e o G j n) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
      BOTotal Q e o G n x → BEBox Q e o m k n x := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,hc,early⟩ := byl_initial w data hm hb
  obtain ⟨k,ck⟩ := plus c e
  have hk := rc_succ hc ck
  have nk := roc_live w hc ck
  obtain ⟨i,ki⟩ := plus k e
  have hp := rc_succ (count_one w) two
  have az := am_zero_right w (cd_axis w (count_mul w hp hp four))
  refine ⟨k,hk,nk,?_⟩
  intro t x ht nt hit
  refine rc_induct ht (fun l => ∀ n u, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n l →
    BOTotal Q e o G n u → BEBox Q e o m k n u) ?_ ?_ t x ht nt (bo_inside w) hit
  · rintro l lo n u hn nn ⟨d,hd,nd⟩ _
    exact (nn (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl lo).mp nd)).1).elim
  intro l r _ ih lr n u hn nn nr obs
  obtain ⟨g,hg,ng|bg⟩ := rc_distance w hn hb
  · obtain ⟨y,mu,_⟩ := am_total w (cd_axis w hm) u
    obtain ⟨q,hq,sq⟩ := cd_mul w hn hn
    obtain ⟨v,_,kq⟩ := cd_mul w hk hq
    have kv := be_mono w hk (be_pos w hq (aq_live w sq nn nn)) (am_one_right w (cd_axis w hk)) kq
    exact ⟨y,q,v,mu,sq,kq,be_extent w (within_trans w ⟨e,count_one w,ck⟩ kv)
      (early n u hn nn ⟨g,hg,ng⟩ obs y mu)⟩
  refine byl_step w data hm (rc_null am_refl) hk nk ki two four am az hn nn ?_ ?_
    (late n hn nn ⟨g,hg,bg⟩) obs
  · intro _ _ _ ol
    exact ⟨n,hn,an_swap w ((rc_add_zero w ((am_zero w ol).mpr (.inl am_refl))).mpr am_refl)⟩
  rintro d v hd nd ⟨q,hq,nq,dq⟩ read
  obtain ⟨s,hs,se⟩ := (rc_cases hq).resolve_left nq
  obtain ⟨z,ds⟩ := plus d s
  have dl := within_trans w (show Within Q e o d z from ⟨s,hs,ds⟩)
    (be_skip w (defect_assoc w ds se dq) lr nr)
  exact .inl (be_more w hd ⟨e,count_one w,ki⟩ (ih d v hd nd dl read))

#print axioms byl_initial
#print axioms byl_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
