import BWnBudgetCost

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

/-- On a block of d consecutive spacings, if every scaled cost is
    at most t then the scaled increase of the scan is at most d t. -/
theorem bwn_budget_block (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hb : rc_count Q e o b)
    (hm : rc_count Q e o m) (ht : rc_count Q e o t)
    (rule : ∀ i x y, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o b i →
      BWnCost Q e o n i x → am_mul Q e o m x y → Within Q e o y t)
    (old : BOScan Q e o (BWnCost Q e o n) o b s) (hd : rc_count Q e o d)
    (bi : IntrinsicSum Q b d i) (scan : BOScan Q e o (BWnCost Q e o n) o i u) :
    ∃ v x y, rc_count Q e o v ∧ IntrinsicSum Q s v u ∧
      am_mul Q e o m v x ∧ am_mul Q e o d t y ∧ Within Q e o x y := by
  have data := bwn_cost_data w hn
  refine rc_induct hd (fun j => ∀ a z, IntrinsicSum Q b j a →
    BOScan Q e o (BWnCost Q e o n) o a z →
    ∃ v x y, rc_count Q e o v ∧ IntrinsicSum Q s v z ∧
      am_mul Q e o m v x ∧ am_mul Q e o j t y ∧ Within Q e o x y) ?_ ?_ i u bi scan
  · intro j jo a z ba read
    have sz := bo_prefix w am_refl (fun x y h k hx nx _ => data.2.2 x y h k hx nx)
      old read ((rc_add_zero w jo).mp ba)
    exact ⟨o,o,o,rc_null am_refl,(rc_add_zero w am_refl).mpr sz,
      am_zero_right w (cd_axis w hm),am_move w am_zero_left (am_rev jo) am_refl am_refl,
      bo_inside w⟩
  intro j l hj ih jl a z ba read
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,bj⟩ := plus b j
  have hc := count_add w hb hj bj
  have ca := defect_assoc w bj jl ba
  have ha := rc_succ hc ca
  have na := roc_live w hc ca
  obtain ⟨g,prev⟩ := bo_exists w data (rc_null am_refl) hc
  obtain ⟨v,x,y,hv,sv,mv,jt,xy⟩ := ih c g bj prev
  obtain ⟨A,hit⟩ := data.1 a ha na
  obtain ⟨B,mA,_⟩ := am_total w (cd_axis w hm) A
  have Bt := rule a A B ha na ⟨l,rc_succ hj jl,roc_live w hj jl,ba⟩ hit mA
  obtain ⟨V,vA⟩ := plus v A
  obtain ⟨H,mV,_⟩ := am_total w (cd_axis w hm) V
  obtain ⟨L,_,lt⟩ := cd_mul w (rc_succ hj jl) ht
  obtain ⟨_,_,_,div,root,qr⟩ := hit
  exact ⟨V,H,L,count_add w hv (count_mul w div.1 root.1 qr) vA,
    az_rotate w sv vA (bk_next w data hc ca prev ⟨_,_,_,div,root,qr⟩ read),mV,lt,
    bds_harmonic_add w xy Bt (ag_distrib w vA mv mA mV)
      (ad_right w (an_group w) jl jt am_one_left lt)⟩

/-- Four costs at and after the spacing 4j cost at most half the
    single reading at j. -/
theorem bwn_budget_four (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pp : am_mul Q e o p p m)
    (hj : rc_count Q e o j) (mj : am_mul Q e o m j g) (bg : IntrinsicSum Q b e g)
    (hb : rc_count Q e o b) (left : BWnCost Q e o n j t)
    (old : BOScan Q e o (BWnCost Q e o n) o b s) (bi : IntrinsicSum Q b m i)
    (scan : BOScan Q e o (BWnCost Q e o n) o i u) :
    ∃ v z, IntrinsicSum Q s v u ∧ am_mul Q e o p v z ∧ Within Q e o z t := by
  have hm := count_mul w hp hp pp
  obtain ⟨l,hl,mp⟩ := cd_mul w hm hp
  have ht : rc_count Q e o t := by
    obtain ⟨_,_,_,div,root,qr⟩ := left
    exact count_mul w div.1 root.1 qr
  obtain ⟨v,x,y,hv,sv,lv,mt,xy⟩ := bwn_budget_block w hn hb hl ht
    (fun _ _ _ _ _ lt => bwn_budget_shrink w hp pp mp hj mj (bcv_less w lt bg) left) old hm bi scan
  obtain ⟨z,hz,pv⟩ := cd_mul w hp hv
  exact ⟨v,z,sv,pv,be_order w hm (aq_live w pp np np) hz ht (bhc_assoc w mp pv lv) mt xy⟩

#print axioms bwn_budget_block
#print axioms bwn_budget_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
