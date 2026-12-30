import OPShiftDepth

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


/-- Every marked input is reached in a recovered number of steps
    starting at an even input with prime norm. -/
theorem op_shift_origin (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (node : OPShiftNode Q e o d x) :
    ∃ y c r k, OPShiftNode Q e o d y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
      CountPrime Q e o r ∧ rc_count Q e o k ∧ OPShiftPath Q e o d o y x k := by
  let S := fun v => OPShiftNode Q e o d v →
    ∃ y c r k, OPShiftNode Q e o d y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
      CountPrime Q e o r ∧ rc_count Q e o k ∧ OPShiftPath Q e o d o y v k
  obtain ⟨i,hi⟩ := turn_exists w
  have plus := (an_group w).reversible.toProbeSum.total
  refine row_count_descent w S ?_ node.1 node
  intro v hv ih mark
  obtain ⟨_,dv,a,b,p,vv,ae,hp,_,pb⟩ := id mark
  have nv : ¬ SameRow Q v o := by
    intro vo
    have ao := (am_zero w vv).mpr (.inl vo)
    have be := am_rev ((rc_add_zero w ao).mp (an_swap w ae))
    obtain ⟨k,hk,pk⟩ := cd_move w pb am_refl be
    exact hp.2.2.1 (factor_one w hp.1 hk pk).1
  obtain ⟨z,vi⟩ := plus v i
  rcases op_dichotomy w hi hv nv vv ae vi with prime|⟨q,s,_,_,hq,qv,hs,_,qs,_⟩
  · exact ⟨v,a,b,o,mark,vv,ae,prime,rc_null am_refl,fun _ base _ => base o am_refl⟩
  have qb : CountDvd Q e o q b := ⟨s,hs,qs⟩
  obtain ⟨t,g,h,ht,dt,tv,tt,ge,qh⟩ := (op_earlier w two hv dv vv ae hq qb).mp qv
  obtain ⟨u,j,n,l,hu,du,ut,uu,je,hl,lb,ln,first⟩ :=
    op_first w two (rc_succ (count_mul w hv hv vv) ae) ht dt tt ge hq qb qh
  have uv := op_limit_strict w hu hv ut tv
  have edge : OPShiftEdge Q e o d u v :=
    ⟨hu,du,uv,mark,j,n,a,b,l,uu,je,vv,ae,hl,ln,lb,first⟩
  obtain ⟨y,c,r,k,start,yy,ce,prime,hk,path⟩ := ih u hu uv (op_shift_edge w two edge).1
  obtain ⟨m,ke⟩ := plus k e
  have ov : Smaller Q e o o v := ⟨v,hv,nv,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
  exact ⟨y,c,r,m,start,yy,ce,prime,rc_succ hk ke,
    fun T base step => step u v k m (path T base step) edge ov ke⟩

#print axioms op_shift_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
