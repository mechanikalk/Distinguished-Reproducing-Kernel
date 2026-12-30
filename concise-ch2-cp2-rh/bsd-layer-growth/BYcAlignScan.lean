import BYcAlignStride

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f a l n p q x y z t u v r s : X}

theorem byc_align_scale (w : rw_marked Q e o f M D P)
    (rel : BEEq Q e o p a x y z t) (hq : rc_count Q e o q)
    (qx : am_mul Q e o q x u) (qy : am_mul Q e o q y v)
    (qz : am_mul Q e o q z r) (qt : am_mul Q e o q t s) :
    BEEq Q e o p a u v r s := by
  obtain ⟨b,c,d,pz,ay,xb,tc⟩ := rel
  obtain ⟨i,qb,_⟩ := am_total w (cd_axis w hq) b
  obtain ⟨j,qc,_⟩ := am_total w (cd_axis w hq) c
  obtain ⟨k,qd,_⟩ := am_total w (cd_axis w hq) d
  exact ⟨i,j,k,packet_commute w qz pz qb,packet_commute w qy ay qc,
    ag_distrib w xb qx qb qd,ag_distrib w tc qt qc qd⟩

/-- Apply the column identity using the very same clearing quotient
    on its four entries. Summing preserves both signed equalities. -/
theorem byc_align_scan (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ha : Whole Q e o a)
    (rel : BEFilter Q e o p a F G)
    (high : BOScan Q e o (BSpSlice Q e o F l) o n x) :
    ∃ y z t, BOScan Q e o (BSpSlice Q e o (BKStride Q e o F p) l) o n y ∧
      BOScan Q e o (BSpSlice Q e o (BKStride Q e o (BKStride Q e o F p) p) l) o n z ∧
      BOScan Q e o (BSpSlice Q e o G l) o n t ∧ BEEq Q e o p a x y z t := by
  have first := bk_stride w data hp np
  have second := bk_stride w first hp np
  have plus := (an_group w).reversible.toProbeSum.total
  refine high (fun n x => ∃ y z t,
    BOScan Q e o (BSpSlice Q e o (BKStride Q e o F p) l) o n y ∧
    BOScan Q e o (BSpSlice Q e o (BKStride Q e o (BKStride Q e o F p) p) l) o n z ∧
    BOScan Q e o (BSpSlice Q e o G l) o n t ∧ BEEq Q e o p a x y z t) ?_ ?_
  · intro d u do' uo
    exact ⟨o,o,o,bo_start do' am_refl,bo_start do' am_refl,bo_start do' am_refl,
      o,o,o,am_zero_right w (cd_axis w hp),am_zero_right w (am_star_axis w (whole_real w ha)),
      (rc_add_zero w am_refl).mpr uo,(rc_add_zero w am_refl).mpr am_refl⟩
  rintro i d u v hi ⟨b,c,k,bs,cs,ks,prev⟩ id' step
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  obtain ⟨hit,r,⟨q,x,hq,dq,dx,qx⟩,ur⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨y,dy⟩ := first.1 d hd nd
  obtain ⟨z,dz⟩ := second.1 d hd nd
  obtain ⟨t,dt⟩ := out.1 d hd nd
  obtain ⟨s,qy,_⟩ := am_total w (cd_axis w hq) y
  obtain ⟨m,qz,_⟩ := am_total w (cd_axis w hq) z
  obtain ⟨j,qt,_⟩ := am_total w (cd_axis w hq) t
  obtain ⟨B,addB⟩ := plus b s
  obtain ⟨C,addC⟩ := plus c m
  obtain ⟨K,addK⟩ := plus k j
  have term := byc_align_scale w (rel d x y z t hd nd dx dy dz dt) hq qx qy qz qt
  exact ⟨B,C,K,bo_next hi bs id' (.inl ⟨hit,s,⟨q,y,hq,dq,dy,qy⟩,addB⟩),
    bo_next hi cs id' (.inl ⟨hit,m,⟨q,z,hq,dq,dz,qz⟩,addC⟩),
    bo_next hi ks id' (.inl ⟨hit,j,⟨q,t,hq,dq,dt,qt⟩,addK⟩),
    be_scan_add w prev term ur addB addC addK⟩

#print axioms byc_align_scale
#print axioms byc_align_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
