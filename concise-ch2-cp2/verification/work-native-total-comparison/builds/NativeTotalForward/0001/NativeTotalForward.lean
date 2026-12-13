import NativeTotalProjection

/-! First compare propagation with an arbitrary terminal predicate. The recovered expansion proves contact before the projection comparison uses it. -/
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

theorem joint_start (p : Spine (Links K) e f o) (w : Trial K e f o) (x y z : X) :
    JointRead K e f o x y z ↔ ∃ h t b, JointEntry K e f o e e h ∧ JointStop K e f o t ∧
      JointEntry K e f o x y b ∧ JointTrack K e f o b h z t :=
  ⟨fun h => h.2.2,fun h => ⟨joint_address p w x,joint_address p w y,h⟩⟩

theorem joint_evolve (p : Spine (Links K) e f o) (w : Trial K e f o) :
    Agree (JointRead K e f o) (Evolve (Links K) e f o (JointStop K e f o)) := by
  intro x y z
  apply (joint_start p w x y z).trans
  exact exists_congr fun h => exists_congr fun t => exists_congr fun b =>
    and_congr (joint_entry p w e e h) (and_congr Iff.rfl (and_congr (joint_entry p w x y b)
      ((joint_track p w b h z t).trans (pencil_track p b h z t))))

theorem joint_direct (p : Spine (Links K) e f o) (w : Trial K e f o) (a : Anchor (Links K) e) :
    Agree (JointRead K e f o) (DirectRead (Links K) K e f o) := by
  intro x y z
  apply (joint_start p w x y z).trans
  exact exists_congr fun h => exists_congr fun t => exists_congr fun b =>
    and_congr (joint_entry p w e e h) (and_congr (joint_stop p w a t)
      (and_congr (joint_entry p w x y b) (joint_track p w b h z t)))

theorem WholeComparison.expand (m : WholeComparison K) (w : Trial K e f o) (s : Transverse K e f) :
    Expansion (Links K) K e f o (JointStop K e f o) :=
  expand_at (m.site w s) (fun _ _ => Or.inl) m.live fun x y z =>
    (m.read w s x y z).trans (joint_evolve (m.spine w s) w x y z)

theorem WholeComparison.observed (m : WholeComparison K) (w : Trial K e f o) (s : Transverse K e f) :
    Observed (Links K) K e f o := by
  have p := m.spine w s
  have a := (m.expand w s).contact
  exact expand_at (m.site w s) (fun _ _ => Or.inl) m.live fun x y z =>
    (m.read w s x y z).trans ((joint_direct p w a x y z).trans (direct_observe p K x y z))

theorem WholeComparison.datum (m : WholeComparison K) (w : Trial K e f o) (s : Transverse K e f) :
    Datum K e f o :=
  (m.observed w s).datum ((m.observed w s).recognizes m.admits.2.2)

theorem WholeComparison.reflects (m : WholeComparison K) : Reflects K := by
  obtain ⟨_,_,_,w,s⟩ := m.trial
  exact datum_reflects (m.datum w s)

#print axioms joint_start
#print axioms joint_evolve
#print axioms joint_direct
#print axioms WholeComparison.expand
#print axioms WholeComparison.observed
#print axioms WholeComparison.datum
#print axioms WholeComparison.reflects
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
