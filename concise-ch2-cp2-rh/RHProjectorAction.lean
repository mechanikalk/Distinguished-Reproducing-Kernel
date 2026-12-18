import RHProjector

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

theorem projector_add (w : rw_marked Q e o f M D P)
    (one : Projector Q e o sign Z A B) (two : Projector Q e o sign Z C E)
    (ac : IntrinsicSum Q A.1 C.1 F.1) (ac' : IntrinsicSum Q A.2 C.2 F.2)
    (be : IntrinsicSum Q B.1 E.1 G.1) (be' : IntrinsicSum Q B.2 E.2 G.2) :
    Projector Q e o sign Z F G := by
  obtain ⟨d,a,i,zz,nd,az,id',iz⟩ := one
  obtain ⟨_,b,j,hh,_,cz,mul,jz⟩ := two
  have jd := am_move w mul am_refl (hs_unique w hh zz) am_refl
  have group := an_group w
  obtain ⟨k,ij⟩ := group.reversible.toProbeSum.total i j
  have rk := an_sum_axis w (ad_axis w id') (ad_axis w jd) ij
  obtain ⟨c,kd,_⟩ := am_total w rk d
  have sum {a b c x : X} (ia : am_mul Q e o i x a) (jb : am_mul Q e o j x b)
      (ab : IntrinsicSum Q a b c) : am_mul Q e o k x c := by
    obtain ⟨_,kx,_⟩ := am_total w rk x
    exact am_move w kx am_refl am_refl (group.single (ad_right w group ij ia jb kx) ab)
  exact ⟨d,c,k,zz,nd,hs_add w az cz ac ac' (ad_right w group ij id' jd kd),kd,
    sum iz.1 jz.1 be,sum iz.2 jz.2 be'⟩

theorem projector_smul (w : rw_marked Q e o f M D P)
    (one : Projector Q e o sign Z A B) (input : hs_smul Q e o i A C)
    (output : hs_smul Q e o i B E) : Projector Q e o sign Z C E := by
  obtain ⟨d,a,j,zz,nd,az,jd,jz⟩ := one
  have ri := ad_axis w input.1
  obtain ⟨k,ij,_⟩ := am_total w ri j
  obtain ⟨b,ia,_⟩ := am_total w ri a
  exact ⟨d,b,k,zz,nd,hs_first w az input.1 input.2 ia,am_compose w ij jd ia,
    am_compose w ij jz.1 output.1,am_compose w ij jz.2 output.2⟩

/-- Testing against any vector in the range is insensitive to projection. -/
theorem projector_probe (w : rw_marked Q e o f M D P)
    (one : Projector Q e o sign Z A B) (ic : hs_smul Q e o i Z C) (r : X) :
    hs_form Q e o sign A C r ↔ hs_form Q e o sign B C r := by
  obtain ⟨d,a,k,zz,_,az,kd,kz⟩ := one
  have bz := hs_first w zz kz.1 kz.2 kd
  obtain ⟨j,rj,ij,_⟩ := am_star_total w (ad_axis w ic.1)
  obtain ⟨_,ja,_⟩ := am_total w rj a
  constructor
  · intro h
    exact hs_second w bz ij ic.1 ic.2
      (am_move w ja am_refl am_refl (hs_unique w (hs_second w az ij ic.1 ic.2 ja) h))
  intro h
  exact hs_second w az ij ic.1 ic.2
    (am_move w ja am_refl am_refl (hs_unique w (hs_second w bz ij ic.1 ic.2 ja) h))

theorem projector_adjoint (w : rw_marked Q e o f M D P)
    (one : Projector Q e o sign Z A B) (two : Projector Q e o sign Z C E) (r : X) :
    hs_form Q e o sign B C r ↔ hs_form Q e o sign A E r := by
  have get {A B : X × X} (h : Projector Q e o sign Z A B) :
      ∃ i, hs_smul Q e o i Z B := by
    obtain ⟨_,_,i,_,_,_,_,iz⟩ := h
    exact ⟨i,iz⟩
  obtain ⟨i,ib⟩ := get one
  obtain ⟨j,je⟩ := get two
  refine Iff.trans ?_ (projector_probe w one je r).symm
  constructor
  · intro h
    obtain ⟨s,_,rs,_⟩ := am_star_total w (hs_axis w h)
    exact hs_swap w ((projector_probe w two ib s).mp (hs_swap w h rs)) (am_star_rev w rs)
  intro h
  obtain ⟨s,_,rs,_⟩ := am_star_total w (hs_axis w h)
  exact hs_swap w ((projector_probe w two ib s).mpr (hs_swap w h rs)) (am_star_rev w rs)

theorem projector_unscale (w : rw_marked Q e o f M D P)
    (iz : hs_smul Q e o i Z U) (ni : ¬ SameRow Q i o) :
    ∃ j, hs_smul Q e o j U Z ∧ ¬ SameRow Q j o := by
  obtain ⟨j,rj,nj,_,_,ji,_⟩ := am_inverse w (ad_axis w iz.1) ni
  have back {a b : X} (ia : am_mul Q e o i a b) : am_mul Q e o j b a := by
    obtain ⟨_,jb,_⟩ := am_total w rj b
    exact am_move w jb am_refl am_refl
      (am_congr w (am_compose w ji ia jb) am_one_left am_refl am_refl)
  exact ⟨j,⟨back iz.1,back iz.2⟩,nj⟩

theorem projector_scale (w : rw_marked Q e o f M D P)
    (iz : hs_smul Q e o i Z U) (ni : ¬ SameRow Q i o)
    (one : Projector Q e o sign Z A B) : Projector Q e o sign U A B := by
  obtain ⟨d,a,k,zz,nd,az,kd,kz⟩ := one
  have bz := hs_first w zz kz.1 kz.2 kd
  obtain ⟨j,ju,_⟩ := projector_unscale w iz ni
  obtain ⟨l,kj,_⟩ := am_total w (ad_axis w kd) j
  have lu : hs_smul Q e o l U B :=
    ⟨am_compose w kj ju.1 kz.1,am_compose w kj ju.2 kz.2⟩
  have ri := ad_axis w iz.1
  obtain ⟨p,rp,ip,_⟩ := am_star_total w ri
  obtain ⟨q,pd,_⟩ := am_total w rp d
  obtain ⟨r,iq,_⟩ := am_total w ri q
  obtain ⟨b,pa,_⟩ := am_total w rp a
  have live := aq_live w iq ni (aq_live w pd (fun z => ni ((aq_star_zero w ip).mp z)) nd)
  have uu := hs_first w (hs_second w zz ip iz.1 iz.2 pd) iz.1 iz.2 iq
  exact projector_of_pair w uu live (hs_second w az ip iz.1 iz.2 pa)
    (hs_second w bz ip iz.1 iz.2 pa) lu

/-- Both sides are partial graphs. No extra diagonal test is required. -/
theorem projector_descent (w : rw_marked Q e o f M D P)
    (iz : hs_smul Q e o i Z U) (ni : ¬ SameRow Q i o) :
    Projector Q e o sign Z A B ↔ Projector Q e o sign U A B := by
  obtain ⟨_,ju,nj⟩ := projector_unscale w iz ni
  exact ⟨projector_scale w iz ni,projector_scale w ju nj⟩

theorem projector_transport (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (zu : R Z U) (av : R A V) (bw : R B W)
    (one : Projector Q e o sign Z A B) : Projector Q e o sign U V W := by
  obtain ⟨d,a,i,zz,nd,az,id',iz⟩ := one
  exact ⟨d,a,i,(law zu zu d).mp zz,nd,(law av zu a).mp az,id',
    (hs_preserving_rigid w law all).2.2.2 Z B U W i i (hs_args w zz).1 zu bw am_refl iz⟩

/-- Covariance as exact graph equivalence, even for motions with
    several names for one image row. -/
theorem projector_covariance (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (zu : R Z U) (av : R A V) (bw : R B W) :
    Projector Q e o sign Z A B ↔ Projector Q e o sign U V W := by
  refine ⟨projector_transport w law all zu av bw,?_⟩
  intro two
  have data : ∃ d, hs_form Q e o sign Z Z d ∧ ¬ SameRow Q d o ∧
      Aligned Q e A.1 ∧ Aligned Q e B.1 := by
    obtain ⟨d,a,i,uu,nd,vu,_,iu⟩ := two
    have rw' := am_closed w iu.1 (hs_args w uu).1
    obtain ⟨b,ww⟩ := hs_total w sign rw' rw' W.2 W.2
    exact ⟨d,(law zu zu d).mpr uu,nd,(hs_args w ((law av zu a).mpr vu)).1,
      (hs_args w ((law bw bw b).mpr ww)).1⟩
  obtain ⟨d,zz,nd,ra,rb⟩ := data
  obtain ⟨C,one⟩ := projector_total (A:=A) w zz nd ra
  obtain ⟨d',a,i,hh,nd',az,id',iz⟩ := one
  have rc := am_closed w iz.1 (hs_args w hh).1
  obtain ⟨E,ce⟩ := all C rc
  have other := projector_transport w law all zu av ce
    (show Projector Q e o sign Z A C from ⟨d',a,i,hh,nd',az,id',iz⟩)
  obtain ⟨cb,cb'⟩ := ((hs_preserving_rigid w law all).2.1 C B E W rc rb ce bw).mpr
    (projector_single w other two)
  exact ⟨d',a,i,hh,nd',az,id',am_move w iz.1 am_refl am_refl cb,am_move w iz.2 am_refl am_refl cb'⟩

#print axioms projector_add
#print axioms projector_smul
#print axioms projector_probe
#print axioms projector_adjoint
#print axioms projector_unscale
#print axioms projector_scale
#print axioms projector_descent
#print axioms projector_transport
#print axioms projector_covariance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
