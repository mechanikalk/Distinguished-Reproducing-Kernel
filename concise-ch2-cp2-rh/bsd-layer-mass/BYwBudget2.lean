import BYwBudget1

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

/-- Split the actual prefix at the start of the k-th square block.
    Only its part through i is charged. If i is earlier the increase
    is zero and the earlier prefix is unchanged. -/
theorem byw_budget_segment (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F)
    (pos : ∀ p z, rc_count Q e o p → ¬ SameRow Q p o → F p z → rc_count Q e o z)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (two : IntrinsicSum Q e e q) (three : IntrinsicSum Q q e t)
    (ta : am_mul Q e o t a A) (tb : am_mul Q e o t b B)
    (rule : BYwRule Q e o F a b J n)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (Jk : Smaller Q e o J k)
    (kk : am_mul Q e o k k l) (kg : IntrinsicSum Q k e g) (gg : am_mul Q e o g g h)
    (hi : rc_count Q e o i) (lim : Within Q e o i n) (ih : Smaller Q e o i h)
    (scan : BOScan Q e o F o i s) :
    ∃ r x v u y z, rc_count Q e o r ∧ Smaller Q e o r l ∧ Within Q e o r n ∧
      BOScan Q e o F o r x ∧ rc_count Q e o v ∧ IntrinsicSum Q x v s ∧
      am_mul Q e o l v u ∧ am_mul Q e o l B y ∧ IntrinsicSum Q A y z ∧ Within Q e o u z := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := count_mul w hk hk kk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨y,hy,lB⟩ := cd_mul w hl (count_mul w ht hb tb)
  obtain ⟨P',hP,lb⟩ := cd_mul w hl hb
  obtain ⟨U',aP⟩ := plus a P'
  have hU := count_add w ha hP aP
  obtain ⟨z,hz,tU⟩ := cd_mul w ht hU
  have Ay := ag_distrib w aP ta (packet_commute w lb tb lB) tU
  rcases bds_bound w (.inl hl) hi with il|li
  · exact ⟨i,s,o,o,y,z,hi,il,lim,scan,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl,
      am_zero_right w (cd_axis w hl),lB,Ay,z,hz,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1⟩
  obtain ⟨r,hr,rl⟩ := (rc_cases hl).resolve_left (aq_live w kk nk nk)
  have ri := within_trans w (show Within Q e o r l from ⟨e,count_one w,rl⟩) li
  obtain ⟨d,hd,rd⟩ := ri
  obtain ⟨x,old⟩ := bo_exists w data (rc_null am_refl) hr
  obtain ⟨m,hm,lk⟩ := cd_mul w hl hk
  have hh := count_mul w (rc_succ hk kg) (rc_succ hk kg) gg
  obtain ⟨v,M',D',hv,xv,mv,dU,MD⟩ := byw_budget_scan w data pos hr hm hU (by
    intro p X' Y' hp np rp pi hit mX
    have ph := (bds_bound w (.inl hh) hp).resolve_right
      (fun back => read_no_back w ih (within_trans w back pi))
    have root : BWnRoot Q e o p k := ⟨hk,⟨l,kk,bcv_less w rp rl⟩,
      fun _ _ => byw_budget_below w hk kg gg ph⟩
    exact (rule p k X' hp np (within_trans w pi lim) root hit).2 l m Y' P' U' Jk kk lk mX lb aP)
    old hd rd scan
  obtain ⟨u,hu,lv⟩ := cd_mul w hl hv
  obtain ⟨L',_,tk⟩ := cd_mul w ht hk
  obtain ⟨Z',_,kz⟩ := cd_mul w hk hz
  have dL := byw_budget_length w hk nk kk kg gg rl rd ih two three tk
  have LU := am_compose w (aq_comm w tk (cd_axis w hk)) tU kz
  have DZ := be_mono w hU dL (aq_comm w dU (cd_axis w hU)) (aq_comm w LU (cd_axis w hU))
  exact ⟨r,x,v,u,y,z,hr,⟨e,count_one w,am_one_live w,rl⟩,
    within_trans w ⟨d,hd,rd⟩ lim,old,hv,xv,lv,lB,Ay,
    be_order w hk nk hu hz (bhc_assoc w (aq_comm w lk (cd_axis w hk)) lv mv) kz
      (within_trans w MD DZ)⟩

#print axioms byw_budget_segment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
