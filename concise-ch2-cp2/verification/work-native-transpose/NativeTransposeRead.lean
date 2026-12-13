import NativeTransposeLabel

/-! Redraw both signed tables and both measurements from a single untagged graph. A candidate frame is checked on the table its own movements produce. -/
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

def PartnerCell (Q : X → X → Prop) (e f o x y z : X) :=
  ∃ a b d, FarForm Q e f o x y a ∧ CentreMul Q e f o a a b ∧ CentreMul Q e f o b a d ∧
    ((Origin Q d ∧ Origin Q z) ∨ CentreMul Q e f o d z e)

def SelfFrame (Q : X → X → Prop) (e f o : X) :=
  let K := MovementCell Q e f o
  Equivalent Q (Touches K o) ∧ MarkedCells K e f o

def ReadingFrame (A : X → X → X → Prop) (e f o : X) :=
  (∀ u, Flow.UnitMark A u ↔ u=e) ∧ SelfFrame (Flow.Contact A) e f o

def FromCells (A : X → X → X → Prop)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (x y z : X) :=
  ∃ e f o, ReadingFrame A e f o ∧ op (Flow.Contact A) e f o x y z

def CellInverse (A : X → X → X → Prop) (x y : X) :=
  ∃ e f o, ReadingFrame A e f o ∧ CentreMul (Flow.Contact A) e f o x y e

def CellReturn (A : X → X → X → Prop) :=
  Agree A (FromCells A MotionQ) ∨ Agree A (FromCells A MotionT)

theorem partner_cell (p : Spine Q e f o) (x y z : X) :
    PartnerCell Q e f o x y z ↔ Dual Q e false x y z := by
  constructor
  · rintro ⟨_,_,_,t,k,l,r⟩
    exact ⟨_,(far_form p _ _ _).mp t,_,⟨_,(centre_mul p _ _ _).mp k,
      (centre_mul p _ _ _).mp l⟩,r.imp_right (centre_mul p _ _ _).mp⟩
  rintro ⟨a,t,rest⟩
  obtain ⟨_,⟨_,k,l⟩,r⟩ := (show ∃ d, Cube Q e a d ∧
    ((Origin Q d ∧ Origin Q z) ∨ Projective.inverse Q e d z) from rest)
  exact ⟨_,_,_,(far_form p _ _ _).mpr t,(centre_mul p _ _ _).mpr k,
    (centre_mul p _ _ _).mpr l,r.imp_right (centre_mul p _ _ _).mpr⟩

theorem self_frame : SelfFrame Q e f o ↔ Start Q e f o := by
  refine ⟨fun ⟨g,k⟩ => start_equiv k.start (fun x y => (g x y).symm),fun h => ?_⟩
  have k : Reconstructs Q e f o (MovementCell Q e f o) :=
    direct_dual.mpr ⟨h,movement_cell h.1.spine⟩
  have t := transpose_model.mpr (k.under k.both.1)
  exact ⟨fun x y => (k.both.1 x y).trans (t.contacts x y),(symmetry_test.mpr t).1⟩


theorem ReadingFrame.read (r : ReadingFrame A e f o)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop)
    (l : X → X → X → Prop)
    (canonical : ∀ {b c : X}, Start (Flow.Contact A) e b c →
      Agree (op (Flow.Contact A) e b c) l) : Agree (FromCells A op) l := by
  intro x y z
  constructor
  · rintro ⟨a,_,_,k,t⟩
    obtain rfl := (r.1 a).mp ((k.1 a).mpr rfl)
    exact (canonical (self_frame.mp k.2) _ _ _).mp t
  exact fun t => ⟨_,_,_,r,(canonical (self_frame.mp r.2) _ _ _).mpr t⟩

theorem ReadingFrame.quadrance (r : ReadingFrame A e f o) :
    Agree (FromCells A MotionQ) (quadrance (Flow.Contact A) e true) :=
  r.read _ _ fun s x y q => exists_congr fun t =>
    read_gram s.1.spine s.from_contact (near_form s.1.spine) x y q t

theorem ReadingFrame.spread (r : ReadingFrame A e f o) :
    Agree (FromCells A MotionT) (spread (Flow.Contact A) e true) :=
  r.read _ _ fun s x y t => exists_congr fun q =>
    read_gram s.1.spine s.from_contact (near_form s.1.spine) x y q t

#print axioms PartnerCell
#print axioms SelfFrame
#print axioms ReadingFrame
#print axioms FromCells
#print axioms CellInverse
#print axioms CellReturn
#print axioms partner_cell
#print axioms self_frame
#print axioms ReadingFrame.read
#print axioms ReadingFrame.quadrance
#print axioms ReadingFrame.spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
