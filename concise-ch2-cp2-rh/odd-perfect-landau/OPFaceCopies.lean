import OPCubeTwo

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

/-- Each split of n occurs twice at the new norm c. One copy
    preserves the first reading, the other preserves the second.
    The enlarged readings are both strictly above n. -/
def OPFaceCopies (Q : X → X → Prop) (e o i n k c z t : X) : Prop :=
  ∀ p q, rc_count Q e o p → rc_count Q e o q → am_mul Q e o p q n →
    ∃ a b u v, am_mul Q e o p k a ∧ am_mul Q e o q k b ∧
      Smaller Q e o n a ∧ Smaller Q e o n b ∧
      Gaussian Q e o i u ∧ NormAt Q e o u c ∧
      OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u b ∧
      Gaussian Q e o i v ∧ NormAt Q e o v c ∧
      OPFaceRead Q e o i z v a ∧ OPFaceRead Q e o i t v q ∧ ¬ Associate Q e o i u v

/-- The two lifts occupy disjoint ranges of the first reading.
    This works also when n and the multiplier share a divisor. -/
theorem op_face_copies (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hy : rc_count Q e o y)
    (yy : am_mul Q e o y y h) (he : IntrinsicSum Q h e c) (dy : CountDvd Q e o d y)
    (yi : IntrinsicSum Q y i z) (zt : am_star Q e o z t)
    (hn : rc_count Q e o n) (hk : rc_count Q e o k)
    (large : Smaller Q e o n k) (nk : am_mul Q e o n k c) :
    OPFaceCopies Q e o i n k c z t := by
  intro p q hp hq pq
  have nc := roc_live w (count_mul w hy hy yy) he
  have nn : ¬ SameRow Q n o := fun no => nc ((am_zero w nk).mpr (.inl no))
  obtain ⟨a,ha,pk⟩ := cd_mul w hp hk
  obtain ⟨b,hb,qk⟩ := cd_mul w hq hk
  have pb := op_reassociate w pq qk nk
  have qa := op_reassociate w (aq_comm w pq (cd_axis w hq)) pk nk
  have aq := aq_comm w qa (cd_axis w ha)
  have na := (op_bound w ha hn).resolve_left (fun an => read_no_back w large (within_trans w
    (divisor_within w hk (fun ao => nc ((am_zero w qa).mpr (.inr ao)))
      ⟨p,hp,aq_comm w pk (cd_axis w hk)⟩) an))
  have nb := (op_bound w hb hn).resolve_left (fun bn => read_no_back w large (within_trans w
    (divisor_within w hk (fun bo => nc ((am_zero w pb).mpr (.inr bo)))
      ⟨q,hq,aq_comm w qk (cd_axis w hk)⟩) bn))
  obtain ⟨u,hu,uc,up,ub⟩ := op_face_realize w hi two hy yy he dy yi zt hp hb pb
  obtain ⟨v,hv,vc,va,vq⟩ := op_face_realize w hi two hy yy he dy yi zt ha hq aq
  refine ⟨a,b,u,v,pk,qk,na,nb,hu,uc,up,ub,hv,vc,va,vq,?_⟩
  intro assoc
  have pa := (op_face_class w hi two hy yy he dy yi zt hu uc hv vc up va).mpr assoc
  exact read_no_back w na (divisor_within w ha nn ⟨q,hq,am_move w pq pa am_refl am_refl⟩)

#print axioms OPFaceCopies
#print axioms op_face_copies
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
