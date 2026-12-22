import OPShiftUnique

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

/-- A marked input has no earlier neighbour exactly when its norm
    is prime. Each small prime in its norm supplies an earlier hit,
    from which the first shared prime can be selected. -/
theorem op_shift_root (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (node : OPShiftNode Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e r) :
    (¬ ∃ t, OPShiftEdge Q e o d t y) ↔ CountPrime Q e o r := by
  have hy := node.1
  have dy := node.2.1
  have hr := rc_succ (count_mul w hy hy yy) ce
  have ny : ¬ SameRow Q y o := by
    intro yo
    obtain ⟨a,b,p,ya,ae,hp,_,pb⟩ := node.2.2
    have ao := (am_zero w ya).mpr (.inl yo)
    have be := am_rev ((rc_add_zero w ao).mp (an_swap w ae))
    obtain ⟨k,hk,pk⟩ := cd_move w pb am_refl be
    exact hp.2.2.1 (factor_one w hp.1 hk pk).1
  constructor
  · intro none
    apply (op_sieve w hy ny yy ce).mpr
    intro p hp py pr
    obtain ⟨x,a,b,hx,dx,xy,xx,ae,pb⟩ := (op_earlier w two hy dy yy ce hp pr).mp py
    obtain ⟨t,u,v,q,ht,dt,tx,tt,ue,hq,qr,qv,first⟩ := op_first w two hr hx dx xx ae hp pr pb
    exact none ⟨t,ht,dt,op_limit_strict w ht hy tx xy,node,u,v,c,r,q,tt,ue,yy,ce,hq,qv,qr,first⟩
  rintro prime ⟨t,ht,dt,ty,_,u,v,a,b,q,tt,ue,ya,ae,hq,qv,qb,_⟩
  have br := (an_group w).single ((ag_rows w (am_congr w ya yy am_refl am_refl)
    am_refl am_refl).mp ae) ce
  exact hq.2.2.1 ((op_history w two hy ny dy yy ce).mp prime t u v ht dt ty tt ue q hq.1
    (cd_move w qb am_refl br) qv)

#print axioms op_shift_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
