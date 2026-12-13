import NativeTotalSite
import NativeTotalDirect

/-! Calibration uses the recovered spine. The contact condition is necessary only when comparing the two projection formulas. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem joint_address (p : Spine (Links K) e f o) (w : Trial K e f o) (x : X) :
    Address K e x := by
  obtain ⟨_,_,g,_⟩ := pair_value p x e
  exact ⟨_,(axis_pairing p w.2.2.1 x e _).mpr g⟩

theorem joint_entry (p : Spine (Links K) e f o) (w : Trial K e f o) (x y b : X) :
    JointEntry K e f o x y b ↔ ShiftEntry (Links K) e f o x y b := by
  have same (a : X) : SymmetryPairing K e x y a ↔
      Radial (Links K) e a ∧ SameProbes (Links K) x y a e := by
    apply (axis_pairing p w.2.2.1 x y a).trans
    exact ⟨fun g => ⟨g.1,(probe_equal p g (p.unit_pair g.1)).mpr rfl⟩,
      fun ⟨r,h⟩ => (probe_pair p h a).mpr (p.unit_pair r)⟩
  exact exists_congr fun a => exists_congr fun _ =>
    (and_congr (same a) Iff.rfl).trans and_assoc

theorem joint_form (p : Spine (Links K) e f o) (w : Trial K e f o) (x y b : X) :
    JointEntry K e f o x y b ↔ Projective.form (Links K) e true x y b :=
  (joint_entry p w x y b).trans (shift_entry p x y b)

theorem joint_projection (p : Spine (Links K) e f o) (w : Trial K e f o)
    (a : Anchor (Links K) e) (x y u v : X) :
    JointProjection K e f o x y u v ↔ RowProjection (Links K) e f o x y u v := by
  have c := axis_product p w.2.2.1
  constructor
  · rintro ⟨_,_,_,h,k,r,t⟩
    exact (projection_eq p a ((joint_form p w _ _ _).mp h) ((joint_form p w _ _ _).mp k)).mpr
      ⟨_,(c _ _ _).mp r,(c _ _ _).mp t⟩
  intro g
  obtain ⟨_,_,h,_⟩ := form_value p true x y
  obtain ⟨_,_,k,_⟩ := form_value p true y y
  obtain ⟨_,r,t⟩ := (projection_eq p a h k).mp g
  exact ⟨_,_,_,(joint_form p w _ _ _).mpr h,(joint_form p w _ _ _).mpr k,
    (c _ _ _).mpr r,(c _ _ _).mpr t⟩

theorem joint_round (p : Spine (Links K) e f o) (w : Trial K e f o)
    (a : Anchor (Links K) e) (x y u z : X) :
    RoundTrip K e f o x y u z ↔ BackProjection (Links K) e f o x y u z :=
  exists_congr fun v => and_congr (joint_projection p w a x y u v) (joint_projection p w a y x v z)

theorem joint_stop (p : Spine (Links K) e f o) (w : Trial K e f o)
    (a : Anchor (Links K) e) (t : X) : JointStop K e f o t ↔ RunTo (Links K) K e f o t := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr ?_ Iff.rfl
  constructor
  · exact fun h P st step => h P st fun i j k y v r s d b =>
      step i j k y v r s d ((joint_round p w a j y k v).mp b)
  exact fun h P st step => h P st fun i j k y v r s d b =>
    step i j k y v r s d ((joint_round p w a j y k v).mpr b)

#print axioms joint_address
#print axioms joint_entry
#print axioms joint_form
#print axioms joint_projection
#print axioms joint_round
#print axioms joint_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
