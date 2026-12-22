import OPTrail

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

/-- Join adjacent products by identifying their two readings of x!. -/
theorem op_trail_join (w : rw_marked Q e o f M D P)
    (left : OPTrail Q e o b n u) (bn : IntrinsicSum Q b n x)
    (right : OPTrail Q e o x m v) (nm : IntrinsicSum Q n m k)
    (uv : am_mul Q e o u v z) : OPTrail Q e o b k z := by
  obtain ⟨hn,hu,s,t,l,start,bl,stop,su⟩ := left
  obtain ⟨hm,hv,a,c,j,first,xm,last,av⟩ := right
  have at' := op_fact_unique w first stop ((an_group w).single bn bl)
  have tv := am_move w av at' am_refl am_refl
  exact ⟨count_add w hn hm nm,count_mul w hu hv uv,s,c,j,start,az_rotate w bn nm xm,
    last,op_reassociate w su uv tv⟩

/-- Remove the last row by joining the shorter product to one step. -/
theorem op_trail_strip (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (trail : OPTrail Q e o b j u) (bj : IntrinsicSum Q b j x) :
    ∃ v, OPTrail Q e o b i v ∧ am_mul Q e o x v u := by
  obtain ⟨_,_,_,start,_⟩ := trail.2.2
  obtain ⟨v,old⟩ := op_trail_exists w (op_row_counts w start).1 hi
  obtain ⟨s,t,l,_,bi,stop,_⟩ := old.2.2
  obtain ⟨hl,ht⟩ := op_row_counts w stop
  have lx := bezout_translate w ij bi bj
  have hx := rc_succ hl lx
  obtain ⟨a,_,xt⟩ := cd_mul w hx ht
  have step : OPTrail Q e o l e x :=
    ⟨count_one w,hx,t,a,x,stop,lx,op_fact_step w stop lx xt,aq_comm w xt (cd_axis w ht)⟩
  obtain ⟨z,_,vx⟩ := cd_mul w old.2.1 hx
  have zu := op_trail_unique w (op_trail_join w old bi step ij vx) trail
  exact ⟨v,old,am_move w (aq_comm w vx (cd_axis w hx)) am_refl am_refl zu⟩

/-- Starting at the zero row recovers the factorial itself. -/
theorem op_trail_start (w : rw_marked Q e o f M D P)
    (trail : OPTrail Q e o o n u) : OPFact Q e o n u := by
  refine rc_induct trail.1 (fun i => ∀ v, OPTrail Q e o o i v → OPFact Q e o i v)
    ?_ ?_ u trail
  · intro i io v old R start _
    refine start _ _ _ ?_ io (op_trail_zero w old io)
    rintro a ⟨ha,na,g,hg,ag⟩
    exact na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl io).mp ag)).1
  intro i j hi ih ij v prod
  have oj : IntrinsicSum Q o j j := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  obtain ⟨x,old,jx⟩ := op_trail_strip w hi ij prod oj
  exact op_fact_step w (ih x old) ij jx

#print axioms op_trail_join
#print axioms op_trail_strip
#print axioms op_trail_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
