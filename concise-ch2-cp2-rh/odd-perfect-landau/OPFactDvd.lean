import OPFactPascal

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

/-- Pascal divisibility. At c = a+b remove one factor from c.
    The two preceding divisions put the same product into a and b
    copies of the shorter product. Adding restores c copies. -/
theorem op_fact_dvd (w : rw_marked Q e o f M D P)
    (left : OPFact Q e o a x) (right : OPFact Q e o b y)
    (ab : IntrinsicSum Q a b c) (whole : OPFact Q e o c z)
    (xy : am_mul Q e o x y t) : CountDvd Q e o t z := by
  refine rc_induct (op_row_counts w whole).1 (fun c => ∀ a b x y z t,
    OPFact Q e o a x → OPFact Q e o b y → IntrinsicSum Q a b c →
    OPFact Q e o c z → am_mul Q e o x y t → CountDvd Q e o t z)
    ?_ ?_ a b x y z t left right ab whole xy
  · intro c co a b x y z t first second ab total xy
    have ha := (op_row_counts w first).1
    have hb := (op_row_counts w second).1
    have ao := (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
      ((ag_rows w am_refl am_refl co).mp ab)).1
    exact op_fact_edge w first second ab total xy ao
  intro k c hk ih kc a b x y z t first second ab total xy
  obtain ⟨ha,hx⟩ := op_row_counts w first
  obtain ⟨hb,hy⟩ := op_row_counts w second
  rcases rc_cases ha with ao|⟨i,hi,ia⟩
  · exact op_fact_edge w first second ab total xy ao
  have yx := aq_comm w xy (cd_axis w hy)
  rcases rc_cases hb with bo|⟨j,hj,jb⟩
  · exact op_fact_edge w second first (an_swap w ab) total yx bo
  obtain ⟨u,old,iu⟩ := op_fact_strip w hi ia first
  obtain ⟨v,prev,jv⟩ := op_fact_strip w hj jb second
  obtain ⟨g,short,cg⟩ := op_fact_strip w hk kc total
  have hg := (op_row_counts w short).2
  obtain ⟨p,_,ag⟩ := cd_mul w ha hg
  obtain ⟨q,_,bg⟩ := cd_mul w hb hg
  obtain ⟨r,_,uy⟩ := cd_mul w (op_row_counts w old).2 hy
  obtain ⟨s,_,vx⟩ := cd_mul w (op_row_counts w prev).2 hx
  have rg := ih i b u y g r old second (op_fact_pred w ia kc ab) short uy
  have sg := ih j a v x g s prev first (op_fact_pred w jb kc (an_swap w ab)) short vx
  exact cd_add w (op_fact_scale w iu uy xy rg ag) (op_fact_scale w jv vx yx sg bg)
    (ad_right w (an_group w) ab ag bg cg)

#print axioms op_fact_dvd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
