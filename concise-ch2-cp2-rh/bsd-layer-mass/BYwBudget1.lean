import BYvModel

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

/-- At a fixed endpoint n, the same two nonnegative charges a and b
    bound the scan entries throughout every square block after J. -/
def BYwRule (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (a b J n : X) : Prop :=
  ∀ p j z, rc_count Q e o p → ¬ SameRow Q p o → Within Q e o p n →
    BWnRoot Q e o p j → F p z →
    (Within Q e o j J → SameRow Q z o) ∧
    ∀ l m x y v, Smaller Q e o J j → am_mul Q e o j j l → am_mul Q e o l j m →
      am_mul Q e o m z x → am_mul Q e o l b y → IntrinsicSum Q a y v → Within Q e o x v

/-- Sum a scaled bound over a single interval, keeping both endpoints. -/
theorem byw_budget_scan (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F)
    (pos : ∀ p z, rc_count Q e o p → ¬ SameRow Q p o → F p z → rc_count Q e o z)
    (hb : rc_count Q e o b) (hm : rc_count Q e o m) (ht : rc_count Q e o t)
    (rule : ∀ p x y, rc_count Q e o p → ¬ SameRow Q p o → Smaller Q e o b p →
      Within Q e o p n → F p x → am_mul Q e o m x y → Within Q e o y t)
    (old : BOScan Q e o F o b s) (hd : rc_count Q e o d) (bd : IntrinsicSum Q b d n)
    (scan : BOScan Q e o F o n u) :
    ∃ v x y, rc_count Q e o v ∧ IntrinsicSum Q s v u ∧
      am_mul Q e o m v x ∧ am_mul Q e o d t y ∧ Within Q e o x y := by
  refine rc_induct hd (fun j => ∀ a z, IntrinsicSum Q b j a → Within Q e o a n →
    BOScan Q e o F o a z →
    ∃ v x y, rc_count Q e o v ∧ IntrinsicSum Q s v z ∧
      am_mul Q e o m v x ∧ am_mul Q e o j t y ∧ Within Q e o x y) ?_ ?_ n u bd (bo_inside w) scan
  · intro j jo a z ba _ read
    have sz := bo_prefix w am_refl (fun x y h k hx nx _ => data.2.2 x y h k hx nx)
      old read ((rc_add_zero w jo).mp ba)
    exact ⟨o,o,o,rc_null am_refl,(rc_add_zero w am_refl).mpr sz,
      am_zero_right w (cd_axis w hm),am_move w am_zero_left (am_rev jo) am_refl am_refl,
      bo_inside w⟩
  intro j l hj ih jl a z ba an' read
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,bj⟩ := plus b j
  have hc := count_add w hb hj bj
  have ca := defect_assoc w bj jl ba
  have ha := rc_succ hc ca
  have na := roc_live w hc ca
  obtain ⟨g,prev⟩ := bo_exists w data (rc_null am_refl) hc
  obtain ⟨v,x,y,hv,sv,mv,jt,xy⟩ := ih c g bj (within_trans w ⟨e,count_one w,ca⟩ an') prev
  obtain ⟨A,hit⟩ := data.1 a ha na
  obtain ⟨B,mA,_⟩ := am_total w (cd_axis w hm) A
  have Bt := rule a A B ha na ⟨l,rc_succ hj jl,roc_live w hj jl,ba⟩ an' hit mA
  obtain ⟨Z,vA⟩ := plus v A
  obtain ⟨H',mV,_⟩ := am_total w (cd_axis w hm) Z
  obtain ⟨L',_,lt⟩ := cd_mul w (rc_succ hj jl) ht
  exact ⟨Z,H',L',count_add w hv (pos a A ha na hit) vA,
    az_rotate w sv vA (bk_next w data hc ca prev hit read),mV,lt,
    bds_harmonic_add w xy Bt (ag_distrib w vA mv mA mV)
      (ad_right w (an_group w) jl jt am_one_left lt)⟩

theorem byw_budget_below (w : rw_marked Q e o f M D P) (hj : rc_count Q e o j)
    (jk : IntrinsicSum Q j e k) (kk : am_mul Q e o k k l)
    (low : Smaller Q e o p l) (hr : rc_count Q e o r)
    (rr : am_mul Q e o r r m) (mp : Within Q e o m p) : Within Q e o r j :=
  (bds_bound w (.inl hr) hj).resolve_left (fun jr => read_no_back w low
    (within_trans w (be_both w (rc_succ hj jk) hr (bcv_less w jr jk) kk rr) mp))

/-- A prefix of the block with square root k has at most 3k entries. -/
theorem byw_budget_length (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kk : am_mul Q e o k k l)
    (kg : IntrinsicSum Q k e g) (gg : am_mul Q e o g g h)
    (bl : IntrinsicSum Q b e l) (bd : IntrinsicSum Q b d n) (nh : Smaller Q e o n h)
    (two : IntrinsicSum Q e e q) (three : IntrinsicSum Q q e t)
    (tk : am_mul Q e o t k u) : Within Q e o d u := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hg := rc_succ hk kg
  obtain ⟨m,_,kg'⟩ := cd_mul w hk hg
  obtain ⟨x,kgx⟩ := plus k g
  obtain ⟨y,ny⟩ := plus n e
  have lm := ag_distrib w kg kk (am_one_right w (cd_axis w hk)) kg'
  have mh := ad_right w (an_group w) kg kg' am_one_left gg
  have dx := be_skip w (an_swap w (bp_swap w bd ny bl))
    (an_swap w (az_rotate w lm kgx mh)) (bcv_less w nh ny)
  obtain ⟨z,qk⟩ := plus k k
  have kz := (ri_double w two).mpr qk
  have zu := ad_right w (an_group w) three kz am_one_left tk
  exact within_trans w dx (bds_harmonic_add w (bo_inside w)
    (bds_harmonic_add w (bo_inside w) (be_pos w hk nk) kg qk) kgx (an_swap w zu))

#print axioms BYwRule
#print axioms byw_budget_scan
#print axioms byw_budget_below
#print axioms byw_budget_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
