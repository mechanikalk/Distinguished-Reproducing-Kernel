import BGbInner
import BGbCost
import BGbBase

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

/-- The actual count l and the proposed count k need not agree.
    At every late endpoint, b times the full total is bounded by
    ((l+k)(D+1)+2) triangles, where v ≤ D u. -/
theorem bgb_estimate (w : rw_marked Q e o f M D P) {D' K' : X}
    (left : BOData Q e o V) (right : BOData Q e o W) (full : BOData Q e o H)
    (add : BGeAdd Q e o V W H)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hv : rc_count Q e o v) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (hk : rc_count Q e o k) (hl : rc_count Q e o l) (hd : rc_count Q e o d)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (dN : IntrinsicSum Q d l N) (db : IntrinsicSum Q d k b)
    (Nq : am_mul Q e o N q u) (bq : am_mul Q e o b q a)
    (hD : rc_count Q e o D') (Du : am_mul Q e o D' u c) (vc : Within Q e o v c)
    (De : IntrinsicSum Q D' e K') (lk : IntrinsicSum Q l k h) (hK : am_mul Q e o h K' g)
    (ge : IntrinsicSum Q g e i) (ie : IntrinsicSum Q i e J)
    (rate : BGeRate Q e o v u V) (test : BGbCheck Q e o m v a W) :
    ∃ s, rc_count Q e o s ∧ ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o s n → BOTotal Q e o H n x → am_mul Q e o b x y →
      am_mul Q e o n n z → ∀ r, am_mul Q e o J z r → Box Q e o y r := by
  have hK' := rc_succ hD De
  have hJ := rc_succ (rc_succ (count_mul w (count_add w hl hk lk) hK' hK) ge) ie
  have ha := count_mul w (count_add w hd hk db) hq bq
  obtain ⟨s₁,h₁,inner⟩ := bgb_inner w left hv hu rate
  obtain ⟨s₂,h₂,outer⟩ := test
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,ss⟩ := plus s₁ s₂
  refine ⟨s,count_add w h₁ h₂ ss,?_⟩
  intro n x y z hn nn sn tx bx nz r Jz
  obtain ⟨t,tri⟩ := bo_exists w (bo_sum_data w (ba_ones w)) (rc_null am_refl) hn
  obtain ⟨ht,tz⟩ := bcn_tri w hn tri nz
  obtain ⟨Z,_,vT⟩ := cd_mul w hv ht
  obtain ⟨L,tl⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  obtain ⟨R,tr⟩ := bo_exists w (bo_sum_data w right) (rc_null am_refl) hn
  have hL := bo_signed w (bo_sum_data w left) tl
  have hR := bo_signed w (bo_sum_data w right) tr
  obtain ⟨A,uL,_⟩ := am_total w (cd_axis w hu) L
  obtain ⟨B,aR,_⟩ := am_total w (cd_axis w ha) R
  obtain ⟨E,ez,et⟩ := inner n L t A Z hn nn (within_trans w ⟨s₂,h₂,ss⟩ sn) tl tri uL vT
  obtain ⟨P',bz⟩ := plus B Z
  obtain ⟨U,mP,_⟩ := am_total w (cd_axis w hm) P'
  have ut := outer n R t B Z P' U hn nn (within_trans w ⟨s₁,h₁,an_swap w ss⟩ sn)
    tr tri aR vT bz mP
  have hP := whole_add w (whole_mul w (.inl ha) hR aR) (.inl (count_mul w hv ht vT)) bz
  have pt := bsl_cancel w (.inl hm) nm hP ht mP ut
  obtain ⟨S,_,Kt⟩ := cd_mul w hK' ht
  have ls := bgb_size_inner w hv hu nu ht hL hD De Du vc uL vT ez et Kt
  obtain ⟨Y,_,Jt⟩ := cd_mul w hJ ht
  have lr := (bfs_totals w left right full add).1 n L R x tl tr tx
  exact be_extent w (be_mono w hJ tz Jt Jz)
    (bgb_cost w ht hL hR hk hl hd hq hK' hJ dN db Nq bq lr uL aR ez bz et pt Kt ls
      lk hK ge ie nq y Y bx Jt)

#print axioms bgb_estimate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
