import NativeTranslationOnto
import NativeTranslationLoops

/-! An incidence test using one forward motion and the labels of closed paths of centred parallels. No additive or scalar graph is supplied. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ReturnsMove (Q : X → X → Prop) (e f o a : X) (M : X → X → Prop) :=
  AlongPencil Q f M ∧ M e o ∧ M o a ∧ ∀ z, LoopLabel Q e f o z → Q a z

def MotionTest (Q : X → X → Prop) (e f o : X) :=
  MotionCore Q e f o ∧ ∃ a M, ReturnsMove Q e f o a M

def HasMotion (Q : X → X → Prop) := ∃ e f o, MotionTest Q e f o

theorem ReturnsMove.pivot (m : ReturnsMove Q e f o a M) : PivotMove Q e f o a M :=
  ⟨m.1,m.2.1,m.2.2.1,fun n => n e (m.2.2.2 e (loop_seed Q e f o))⟩

theorem ReturnsMove.loop (m : ReturnsMove Q e f o a M) (d : MotionCore Q e f o)
    (v : LoopLabel Q e f o z) : z=e := by
  have p := m.pivot.spine d
  have k := m.2.2.2 e (loop_seed Q e f o)
  have j := m.2.2.2 z v
  have ra := (p.low a).mpr (m.1.stays m.2.2.1)
  exact p.axis_unique (loop_radial p v) (.inl rfl)
    ((p.change ra m.pivot.2.2.2 _ _).mp (form_same p (p.symmetric j) (p.symmetric k)))

theorem ReturnsMove.start (m : ReturnsMove Q e f o a M) (d : MotionCore Q e f o) :
    Start Q e f o := by
  have p := m.pivot.spine d
  exact ⟨weak_sketch_iff.mpr p,loop_commute p (fun _ => m.loop d),
    (contact_iff p).mpr ⟨_,_,p.origin,m.pivot.opposite d,m.2.2.2 e (loop_seed Q e f o)⟩⟩

theorem motion_test : MotionTest Q e f o ↔ Start Q e f o := by
  refine ⟨fun ⟨d,_,_,m⟩ => m.start d,fun s => ?_⟩
  have p := s.1.spine
  obtain ⟨u,a,ho,ra,neg,hit⟩ := s.from_contact
  have l := sum_laws p
  have w := natural_shift l p.upright ((p.low a).mp ra)
  refine ⟨(motion_converse p).toMotionCore,a,_,slide_relation w,?_,
    (l.reversible.zero p.origin a).2,fun z h => ?_⟩
  · exact p.pin ho ▸ neg
  exact (loop_unique p s.2.1 h).symm ▸ hit

theorem motion_local : MotionTest Q e f o ↔ LocalTest Q e f o :=
  motion_test.trans local_test.symm

theorem motion_section : MotionTest Q e f o ↔ GeneratedTest Q e f o :=
  motion_local.trans local_generated

theorem has_motion : HasMotion Q ↔ HasSection Q :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => motion_section

#print axioms ReturnsMove
#print axioms MotionTest
#print axioms HasMotion
#print axioms ReturnsMove.pivot
#print axioms ReturnsMove.loop
#print axioms ReturnsMove.start
#print axioms motion_test
#print axioms motion_local
#print axioms motion_section
#print axioms has_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
