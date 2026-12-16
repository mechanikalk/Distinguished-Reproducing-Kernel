import NativeFactorsDetect

/-! Carry a direction by a central map returning the shifted row to its original position. Compare probes only on incident columns and their translates. The empty row uses the identity. -/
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

def EqualTests (Q : X → X → Prop) (o x y u v : X) :=
  ∀ (M : X → X → Prop) a b, Generation.Parallel Q M → M o o → M y a → M v b →
    (Q x a ↔ Q u b)

def ContactLift (Q : X → X → Prop) (o x y u w z : X) :=
  (Origin Q x → SameRow Q w z) ∧
  ∃ N b, Generation.Parallel Q N ∧ N o o ∧ N u x ∧ N w b ∧
    ∀ t v, Q x t → PointShift Q o y v t → EqualTests Q o z t b v

def LiftTable (Q : X → X → Prop) (e f o x y a : X) :=
  ((¬ ∃ u, RowChart Q e f o x y u) ∧ Exterior Q e f o o o a) ∨
  ∃ u s t, RowChart Q e f o x y u ∧ ContactLift Q o x y u e s ∧
    ContactLift Q o x y u f t ∧ Exterior Q e f o s t a

theorem equal_tests (p : Spine Q e f o)
    (l : Projective.pairing Q e x y a) (r : Projective.pairing Q e u v b) :
    EqualTests Q o x y u v ↔ a=b := by
  have s := (read_pair p _ _ _).mpr l
  have t := (read_pair p _ _ _).mpr r
  constructor
  · intro g
    apply p.axis_unique s.1 t.1
    intro c rc
    rcases p.split rc with k|n
    · exact ⟨fun h => (k _ (p.symmetric h)).elim,fun h => (k _ (p.symmetric h)).elim⟩
    obtain ⟨_,m,mo,me⟩ := p.normalize rc n
    obtain ⟨_,my⟩ := m.total y
    obtain ⟨_,mv⟩ := m.total v
    exact (s.2 _ _ _ m mo me my).trans
      ((g _ _ _ m mo my mv).trans (t.2 _ _ _ m mo me mv).symm)
  rintro rfl M i j m mo my mv
  obtain ⟨_,me⟩ := m.total e
  exact (s.2 M _ _ m mo me my).symm.trans (t.2 M _ _ m mo me mv)

theorem relay_rows (h : Relay Q e x y w z) (k : SameRow Q z a) : Relay Q e x y w a := by
  obtain ⟨_,_,j,t,r,_,_,m,b,c,d⟩ := h
  exact ⟨_,_,j,t,r,_,_,m,b,c,fun u => (d u).trans (k u)⟩

#print axioms EqualTests
#print axioms ContactLift
#print axioms LiftTable
#print axioms equal_tests
#print axioms relay_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
