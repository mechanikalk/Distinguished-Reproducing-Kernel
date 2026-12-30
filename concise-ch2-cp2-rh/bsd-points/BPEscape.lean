import BPFilter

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


variable {g h A B C R S U V W Y Z : X}

/-- At the unit point the common first change fixes the half step.
    The third distance follows from that step, with no guessed point. -/
theorem bp_quarter (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (contact : BPContact Q e o m e q)
    (third : BPThird Q e o n c m d e e z) (zr : IntrinsicSum Q z n r) :
    am_mul Q e o n m e ∧ am_mul Q e o j r e := by
  have grp := an_group w
  obtain ⟨X',Y',Z',t,xx,xy,yz,mt,tt⟩ := contact
  have xe := am_congr w xx am_one_left am_refl am_refl
  have yn := grp.single ((ag_rows w xe xe am_refl).mp xy) two
  have zq := grp.single ((ag_rows w yn xe am_refl).mp yz) (an_swap w en)
  have nq := (ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two)
    (ro_unit w) (an_swap w en)).2
  obtain ⟨p,mp⟩ := grp.reversible.toProbeSum.total m m
  obtain ⟨_,pq,_⟩ := am_total w (an_sum_axis w (ad_axis w mt) (ad_axis w mt) mp) q
  have eq := am_trans (grp.single (ad_right w grp mp mt mt pq) tt) zq
  have pe := ho_cancel w nq (am_move w pq am_refl am_refl eq) am_one_left
  have half := (ri_double w two).mpr ((ag_rows w am_refl am_refl pe).mp mp)
  obtain ⟨_,_,ee,lz,mm⟩ := third.1
  have ur := grp.single ((ag_rows w (grp.single ee two) am_refl am_refl).mp lz) (an_swap w zr)
  exact ⟨half,aq_quad w half half nn (am_move w mm am_refl am_refl ur) am_one_left⟩

/-- The first contact produces an abscissa beyond both original
    substitutions for the ordinate. Its entire vertical misses both. -/
theorem bp_escape (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (ept : FibrePoint Q e o c e q) (ne : ¬ BPFromContact Q e o c e) :
    ∃ z r y, ZRational Q e o z ∧ ZRational Q e o y ∧ FibrePoint Q e o c z y ∧
      BPFromContact Q e o c z ∧ IntrinsicSum Q z n r ∧ am_mul Q e o j r e ∧
      ¬ SameRow Q z e ∧ ¬ SameRow Q z n ∧ ¬ FibrePoint Q e o c z r ∧
      ∀ t, BPTrace Q e o K L i p z t → BPSquare Q e o t ∧ ¬ FibrePoint Q e o c z t := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  have rq := zr_add w one rn en
  have pos := ro_add w (ro_unit w).1 (ro_unit w).1 two
  have nq := (ro_rise w pos (ro_unit w) (an_swap w en)).2
  obtain ⟨m,d,z,hit,_,third,from',_⟩ := bp_attain w kc lc hi hp pn two en curve one rq ept nq
  obtain ⟨r,zr⟩ := grp.reversible.toProbeSum.total z n
  have jr := (bp_quarter w two en nn hit third zr).2
  have nr : ¬ SameRow Q r o := fun ro => am_one_live w ((am_zero w jr).mpr (.inr ro))
  have ne' : ¬ SameRow Q z e := by
    intro ze
    obtain ⟨x,y,s,l,u,rx,ry,pt,contact,xx,lz,ss⟩ := id from'
    exact ne ⟨x,y,s,l,u,rx,ry,pt,contact,xx,(ag_rows w am_refl ze am_refl).mp lz,ss⟩
  have nn' := (ri_double w two).mp nn
  have nz : ¬ SameRow Q z n := by
    intro zn
    have rj := grp.single ((ag_rows w zn am_refl am_refl).mp zr) nn'
    rcases rr_square_split w (am_move w jr am_refl rj am_refl) am_one_left with je|je
    · have ej := az_rotate w two en nn'
      exact nq (grp.cancel ej (grp.reversible.toProbeSum.zero (ra_origin w) e).2 je)
    exact (ro_rise w (ro_add w pos pos nn') (ro_unit w) je).2 am_refl
  obtain ⟨rz,⟨y,ry,pt⟩,all⟩ := bp_obstruction w kc lc hi hp pn two en curve nn qj from'
  have chord := bsd_chord w kc lc hi hp pn two curve (zr_axis w rz) zr
  refine ⟨z,r,y,rz,ry,pt,from',zr,jr,ne',nz,?_,?_⟩
  · intro other
    exact nz (((chord.mp other).resolve_left nr).resolve_left ne')
  rintro t ⟨a,ea,trace⟩
  refine ⟨all t ⟨a,ea,trace⟩,?_⟩
  intro other
  have ra := zr_sub w rz one ea
  have pair := ap_scalar w (zr_axis w ra)
  have alt := (bsd_diagonal w kc lc hi hp pn two curve pair ea trace).mp other
  rcases alt with hidden|ao|ae
  · obtain ⟨_,aa,_⟩ := am_total w (zr_axis w ra) a
    have root := (bsd_hidden w kc lc pair aa two (an_swap w en)).mp hidden
    have zero := (hj_trace w kc lc hi hp pn aa en).mpr root
    exact (bsd_rational w kc lc hi ra zero).2 am_refl
  · exact ne' (am_rev ((rc_add_zero w ao).mp ea))
  exact nz (grp.single ((ag_rows w am_refl ae am_refl).mp ea) two)

#print axioms bp_quarter
#print axioms bp_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
