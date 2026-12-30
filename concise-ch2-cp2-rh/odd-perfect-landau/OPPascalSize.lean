import OPPascalLimit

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

/-- The same removal that proves divisibility bounds the quotient.
    Each of the two shorter scans costs at most one preceding power. -/
theorem op_pascal_size (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (left : OPFact Q e o a x) (right : OPFact Q e o b y)
    (ab : IntrinsicSum Q a b c) (whole : OPFact Q e o c z)
    (xy : am_mul Q e o x y t) (pow : rpow_at Q e o d c p)
    (tp : am_mul Q e o t p r) : Within Q e o z r := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  refine rc_induct (op_row_counts w whole).1 (fun c => ∀ a b x y z t p r,
    OPFact Q e o a x → OPFact Q e o b y → IntrinsicSum Q a b c →
    OPFact Q e o c z → am_mul Q e o x y t → rpow_at Q e o d c p →
    am_mul Q e o t p r → Within Q e o z r)
    ?_ ?_ a b x y z t p r left right ab whole xy pow tp
  · intro c co a b x y z t p r first second ab total xy pow tp
    have ha := (op_row_counts w first).1
    have hb := (op_row_counts w second).1
    have ao := (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
      ((ag_rows w am_refl am_refl co).mp ab)).1
    exact op_pascal_edge w first second ab total xy ao
      (op_period_power_count w hd pow) (op_pow_live w nd pow) tp
  intro k c hk ih kc a b x y z t p r first second ab total xy pow tp
  obtain ⟨ha,hx⟩ := op_row_counts w first
  obtain ⟨hb,hy⟩ := op_row_counts w second
  rcases rc_cases ha with ao|⟨i,hi,ia⟩
  · exact op_pascal_edge w first second ab total xy ao
      (op_period_power_count w hd pow) (op_pow_live w nd pow) tp
  have yx := aq_comm w xy (cd_axis w hy)
  rcases rc_cases hb with bo|⟨j,hj,jb⟩
  · exact op_pascal_edge w second first (an_swap w ab) total yx bo
      (op_period_power_count w hd pow) (op_pow_live w nd pow) tp
  obtain ⟨u,old,iu⟩ := op_fact_strip w hi ia first
  obtain ⟨v,prev,jv⟩ := op_fact_strip w hj jb second
  obtain ⟨g,short,cg⟩ := op_fact_strip w hk kc total
  have hg := (op_row_counts w short).2
  obtain ⟨l,_,ag⟩ := cd_mul w ha hg
  obtain ⟨m,_,bg⟩ := cd_mul w hb hg
  obtain ⟨h,_,dh,_⟩ := rpow_total w (cd_axis w hd) hk
  have hh := op_period_power_count w hd dh
  obtain ⟨s,_,ts⟩ := cd_mul w (count_mul w hx hy xy) hh
  obtain ⟨f',hf,uy⟩ := cd_mul w (op_row_counts w old).2 hy
  obtain ⟨q,hq,vx⟩ := cd_mul w (op_row_counts w prev).2 hx
  obtain ⟨r',_,fh⟩ := cd_mul w hf hh
  obtain ⟨t',_,qh⟩ := cd_mul w hq hh
  have gr := ih i b u y g f' h r' old second (op_fact_pred w ia kc ab) short uy dh fh
  have gt := ih j a v x g q h t' prev first (op_fact_pred w jb kc (an_swap w ab)) short vx dh qh
  exact op_limit_add w (op_pascal_side w ha iu uy xy fh ts gr ag)
    (op_pascal_side w hb jv vx yx qh ts gt bg) (ad_right w (an_group w) ab ag bg cg)
    (ag_distrib w ((ri_double w two).mp ((rpow_step w dh kc).mp pow)) ts ts tp)

#print axioms op_pascal_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
