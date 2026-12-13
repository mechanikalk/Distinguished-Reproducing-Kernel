import NativeCompleteBook

/-! Observing a point restricts the available motions to its stabilizer. -/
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

def Reach (G : (X → X → Prop) → Prop) (e x : X) :=
  ∃ D, G D ∧ D e x

def Reversible (Q : X → X → Prop) (G : (X → X → Prop) → Prop) (y : X) :=
  ∃ D z, G D ∧ D y z ∧ HalfTurn Q y z

def Stabilize (G : (X → X → Prop) → Prop) (y : X) (D : X → X → Prop) :=
  G D ∧ D y y

def Still (Q : X → X → Prop) (G : (X → X → Prop) → Prop) :=
  ∀ D, G D → ∀ u v, D u v → SameRow Q u v

def Inspect (Q : X → X → Prop) (G : (X → X → Prop) → Prop)
    (A : X → X → X → X → Prop) (e o t : X) (F : (X → X → Prop) → Prop) (x u : X) :=
  ∀ P : ((X → X → Prop) → Prop) → X → X → Prop, P G o t →
    (∀ H a b y v, P H a b → Reach G e y → Reversible Q H y → A a y b v →
      P (Stabilize H y) y v) → P F x u

def CompleteRead (Q : X → X → Prop) (G : (X → X → Prop) → Prop)
    (A : X → X → X → X → Prop) (e o t u : X) :=
  ∃ F x, Inspect Q G A e o t F x u ∧ Still Q F

theorem Inspect.start : Inspect Q G A e o t G o t := fun _ init _ => init

theorem Inspect.take (w : Inspect Q G A e o t F x u)
    (r : Reach G e y) (v' : Reversible Q F y) (g : A x y u v) :
    Inspect Q G A e o t (Stabilize F y) y v :=
  fun P init step => step _ _ _ _ _ (w P init step) r v' g

theorem Inspect.change (w : Inspect Q G A e o t F x u) (eq : ∀ D, G D ↔ H D) :
    ∃ M, Inspect Q H A e o t M x u ∧ ∀ D, F D ↔ M D := by
  apply w (fun U z a => ∃ M, Inspect Q H A e o t M z a ∧ ∀ D, U D ↔ M D)
    ⟨_,.start,eq⟩
  rintro U z a y v ⟨M,run,b⟩ ⟨D,d,de⟩ ⟨N,k,n,ny,h⟩ act
  exact ⟨_,run.take ⟨D,(eq _).mp d,de⟩ ⟨N,k,(b _).mp n,ny,h⟩ act,
    fun T => and_congr (b T) Iff.rfl⟩

theorem complete_read_congr (eq : ∀ D, G D ↔ H D) :
    CompleteRead Q G A e o t u ↔ CompleteRead Q H A e o t u := by
  constructor
  · rintro ⟨_,_,run,still⟩
    obtain ⟨_,w,b⟩ := run.change eq
    exact ⟨_,_,w,fun D d => still D ((b D).mpr d)⟩
  rintro ⟨_,_,run,still⟩
  obtain ⟨_,w,b⟩ := run.change (fun D => (eq D).symm)
  exact ⟨_,_,w,fun D d => still D ((b D).mpr d)⟩

#print axioms Reach
#print axioms Reversible
#print axioms Stabilize
#print axioms Still
#print axioms Inspect
#print axioms CompleteRead
#print axioms Inspect.start
#print axioms Inspect.take
#print axioms Inspect.change
#print axioms complete_read_congr
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
