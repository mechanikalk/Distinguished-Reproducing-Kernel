import BWRoots
import BWPartner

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Observe two distinct live positions on the companion with a
    common slope. Keep the squared slope and ordinate difference. -/
def BWChord (Q : X → X → Prop) (e o A J V B Z Y m T U : X) : Prop :=
  BZDual Q e o A J V B ∧ BZDual Q e o A J Z Y ∧
    ¬ SameRow Q V o ∧ ¬ SameRow Q Z o ∧ ¬ SameRow Q V Z ∧
    am_mul Q e o m V B ∧ am_mul Q e o m Z Y ∧
    am_mul Q e o m m T ∧ IntrinsicSum Q Y U B

/-- The companion observations determine their sum and product.
    Neither relation was asked for in the observation. -/
theorem bw_observe (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (chord : BWChord Q e o A J V B Z Y m T U) :
    am_mul Q e o V Z F ∧ (∃ S, IntrinsicSum Q V Z S ∧ IntrinsicSum Q T E S) ∧
      ZRational Q e o m ∧ ∃ b, IntrinsicSum Q Z b V ∧ am_mul Q e o m b U := by
  obtain ⟨left,right,nv,nz,ne,mv,mz,mm,yu⟩ := chord
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨R,vr⟩ := by_div w (zr_axis w left.1) nv F
  obtain ⟨N,zn⟩ := by_div w (zr_axis w right.1) nz F
  obtain ⟨S,vs⟩ := plus V R
  obtain ⟨a,za⟩ := plus Z N
  have first := (bw_partner w two en qd Ad aa he jf vr nv mv mm vs left.1 left.2.1).mp left
  have second := (bw_partner w two en qd Ad aa he jf zn nz mz mm za right.1 right.2.1).mp right
  obtain ⟨prod,sum⟩ := bw_roots w ne vr zn vs
    ((ag_rows w am_refl am_refl (grp.single second first)).mp za)
  obtain ⟨b,zb⟩ := grp.reversible.onto Z V
  obtain ⟨_,mb,_⟩ := am_total w (ad_axis w mm) b
  have hm := bp_div w left.1 left.2.1 nv (aq_comm w mv (zr_axis w left.1))
  exact ⟨prod,⟨S,sum,first⟩,hm,b,zb,
    am_move w mb am_refl am_refl (grp.cancel (ag_distrib w zb mz mb mv) yu am_refl)⟩

/-- Conversely the partner of any live companion point, with
    ordinate obtained by the same slope, is a second point. -/
theorem bw_complete (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (left : BZDual Q e o A J V B) (prod : am_mul Q e o V Z F)
    (mv : am_mul Q e o m V B) (mz : am_mul Q e o m Z Y)
    (mm : am_mul Q e o m m T) (yu : IntrinsicSum Q Y U B) :
    BWChord Q e o A J V B Z Y m T U := by
  obtain ⟨nv,nz,ne⟩ := bw_distances w hJ nJ jf left.1 prod
  obtain ⟨S,vs⟩ := (an_group w).reversible.toProbeSum.total V Z
  have first := (bw_partner w two en qd Ad aa he jf prod nv mv mm vs left.1 left.2.1).mp left
  have hm := bp_div w left.1 left.2.1 nv (aq_comm w mv (zr_axis w left.1))
  have hz := bp_div w left.1 (zr_neg w (zr_whole w (.inl hJ)) jf) nv prod
  have right := (bw_partner w two en qd Ad aa he jf (aq_comm w prod (zr_axis w hz)) nz mz mm
    (an_swap w vs) hz (zr_mul w hm hz mz)).mpr first
  exact ⟨left,right,nv,nz,ne,mv,mz,mm,yu⟩

#print axioms BWChord
#print axioms bw_observe
#print axioms bw_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
