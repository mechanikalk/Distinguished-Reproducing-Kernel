import OPLogWindow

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


/-- The next repetition count suffices at every bound. The scale
    itself exceeds the bound, with both constants fixed in advance. -/
theorem op_log_gather {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hH : rc_count Q e o H) :
    ∃ W C, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ rc_count Q e o C ∧
    ∀ b, rc_count Q e o b → ∃ T R D' Z, IntrinsicSum Q b e T ∧ am_mul Q e o W T R ∧
      rc_count Q e o R ∧ Smaller Q e o b R ∧ am_mul Q e o C R D' ∧
      rpow_at Q e o d D' Z ∧ OPLogFamily Q e o d b H W T R Z := by
  obtain ⟨W,C,hW,nW,hC,choose⟩ := op_log_window w two three four hH
  refine ⟨W,C,hW,nW,hC,?_⟩
  intro b hb
  obtain ⟨T,be⟩ := (an_group w).reversible.toProbeSum.total b e
  have hT := rc_succ hb be
  have bt : Smaller Q e o b T := ⟨e,count_one w,am_one_live w,be⟩
  obtain ⟨R,D',Z,wt,cr,pw,family⟩ := choose b T hb hT bt
  have hR := count_mul w hW hT wt
  have tr := divisor_within w hT (aq_live w wt nW (roc_live w hb be))
    ⟨W,hW,aq_comm w wt (cd_axis w hT)⟩
  exact ⟨T,R,D',Z,be,wt,hR,(op_bound w hR hb).resolve_left fun rb =>
    read_no_back w bt (within_trans w tr rb),cr,pw,family⟩

/-- In particular one fixed coefficient works arbitrarily far out.
    The residual and the norm are squarefree. Primality of the whole
    norm is still equivalent to the residual being the unit. -/
theorem op_log_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    ∃ C, rc_count Q e o C ∧ ∀ b, rc_count Q e o b →
    ∃ R D' Z x a n p q y z, rc_count Q e o R ∧ Smaller Q e o b R ∧
      am_mul Q e o C R D' ∧ rpow_at Q e o d D' Z ∧ rc_count Q e o x ∧
      Smaller Q e o b x ∧ CountDvd Q e o d x ∧ Within Q e o x Z ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
      rc_count Q e o q ∧ am_mul Q e o p q n ∧ am_mul Q e o R x y ∧
      Smaller Q e o y p ∧ am_mul Q e o R q z ∧ Within Q e o z x ∧
      OPClean Q e o q ∧ OPClean Q e o n ∧ (CountPrime Q e o n ↔ SameRow Q q e) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨_,C,_,_,hC,choose⟩ := op_log_gather w two three four (count_one w)
  refine ⟨C,hC,?_⟩
  intro b hb
  obtain ⟨_,R,D',Z,_,_,hR,br,cr,pw,_,_,S,_,_,_,rows,all,_⟩ := choose b hb
  obtain ⟨p,sp⟩ := op_crowd_row rows (am_one_live w)
  obtain ⟨q,clean,⟨hp,hq,x,a,n,y,z,hx,bx,_,_,dx,_,xx,ae,pq,rx,yp,rq,zx,xz,cn,test⟩,_⟩ := all p sp
  exact ⟨R,D',Z,x,a,n,p,q,y,z,hR,br,cr,pw,hx,bx,dx,xz,xx,ae,hp,hq,pq,rx,yp,rq,zx,clean,cn,test⟩

#print axioms op_log_gather
#print axioms op_log_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
