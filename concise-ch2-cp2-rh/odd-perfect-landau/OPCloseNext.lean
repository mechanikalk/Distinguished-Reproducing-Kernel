import OPCloseRead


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


/-- The mark belongs to the original input. Its gap and the
    quotient of the gap norm follow uniquely by cancellation. -/
theorem op_close_unique {F : X} (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (left : OPCloseAt Q e o F y p r k) (right : OPCloseAt Q e o F y q s j) :
    SameRow Q p q ∧ SameRow Q r s ∧ SameRow Q k j := by
  obtain ⟨hp,_,hr,nr,yr,_,⟨a,b,yy,ae,pb⟩,c,g,rr,ce,pk⟩ := left
  obtain ⟨hq,_,hs,ns,ys,_,⟨A,B,ya,eb,QB⟩,C,G,ss,ec,qj⟩ := right
  have law := an_group w
  have Bb := law.single ((ag_rows w (am_congr w ya yy am_refl am_refl) am_refl am_refl).mp eb) ae
  obtain ⟨u,hu,pu⟩ := pb
  have qp := (op_large w hy ny yy ae hp ⟨r,hr,nr,yr⟩ hu pu).2.2.1 q hq
    ⟨s,hs,ns,ys⟩ (cd_move w QB am_refl Bb)
  have rs := law.cancel yr ys (am_rev qp)
  have gG := law.single ((ag_rows w (am_congr w rr ss rs rs) am_refl am_refl).mp ce) ec
  exact ⟨am_rev qp,rs,(am_cancel w hp.2.1 pk (am_move w qj qp am_refl am_refl)).mpr gG⟩

/-- A further short step uses the same quotient k. -/
theorem op_close_next {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (prev : OPCloseAt Q e o F y p r k) (edge : OPShiftEdge Q e o d y x)
    (ty : am_mul Q e o t y v) (xv : Within Q e o x v) :
    ∃ q s, OPCloseAt Q e o F x q s k ∧ IntrinsicSum Q p r x ∧ IntrinsicSum Q r k s := by
  obtain ⟨P',R,K,q,s,_,_,now,last,px,rs,_⟩ := op_close_read w two three four five edge ty xv
  obtain ⟨a,b,yy,ae,pb⟩ := id prev.2.2.2.2.2.2.1
  have ny : ¬ SameRow Q y o := by
    intro yo
    have ao := (am_zero w yy).mpr (.inl yo)
    have be := (rc_add_zero w ao).mp (an_swap w ae)
    obtain ⟨u,hu,pu⟩ := cd_move w pb am_refl (am_rev be)
    exact prev.1.2.2.1 (factor_one w prev.1.1 hu pu).1
  obtain ⟨pp,rr,kk⟩ := op_close_unique w edge.1 ny prev now
  obtain ⟨hq,miss,hs,ns,xs,_,norm,c,g,ss,ce,qk⟩ := last
  exact ⟨q,s,⟨hq,miss,hs,ns,xs,prev.2.2.2.2.2.1,norm,c,g,ss,ce,
    am_move w qk am_refl (am_rev kk) am_refl⟩,
    (ag_rows w pp rr am_refl).mpr px,(ag_rows w rr kk am_refl).mpr rs⟩

#print axioms op_close_unique
#print axioms op_close_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
