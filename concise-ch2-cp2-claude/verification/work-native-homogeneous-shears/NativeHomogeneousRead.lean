import NativeHomogeneousLoop
import NativeHomogeneousVolume
import NativeHomogeneousLoose

/-! In a homogeneous frame, compare the common displacement of the three slots with the reading in the first slot. A table is observed only through labels shared by the entire origin row. -/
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

variable {M N D : X → X → Prop}

def Displaced (Q : X → X → Prop) (e f o x z : X) :=
  ∃ M h, AlongPencil Q f M ∧ M o e ∧ M x h ∧ FrameRead Q e f o h z

def RawReturn (Q : X → X → Prop) (e f o : X) :=
  ∀ x z, Radial Q e x → Displaced Q e f o x o → Displaced Q e f o o z → Q x z

def OriginReading (K : X → X → X → Prop) (o x z : X) :=
  (∃ v, ConstantRow K o v) ∧ ∀ v, ConstantRow K o v → K x v z

def ReadsFrame (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, Radial (KernelEdges K) e x → ∀ z,
    OriginReading K o x z ↔ Displaced (KernelEdges K) e f o x z

def HomogeneousTest (K : X → X → X → Prop) (e f o : X) :=
  LoosePlane (KernelEdges K) e f o ∧ Local K ∧ ReadsFrame K e f o

theorem LoosePlane.receives (g : LoosePlane Q e f o) (h : FrameRead Q e f o e z) :
    Displaced Q e f o o z := by
  obtain ⟨_,_,m,me,_⟩ := g.2.2.2.2.2.2
  exact ⟨_,_,m,me,me,h⟩

theorem LoosePlane.self (g : LoosePlane Q e f o) : Displaced Q e f o o e :=
  g.receives ⟨.inl rfl,fun _ _ h => h⟩

theorem raw_active (g : LoosePlane Q e f o) (r : RawReturn Q e f o) :
    ¬ Origin Q e := by
  intro he
  have oe := g.collapse he e
  have v : Displaced Q e f o o o := oe ▸ g.self
  exact g.1 _ (r o e (zero_axis g.1) v g.self)

theorem ReadsFrame.feedback (read : ReadsFrame K e f o)
    (l : Local K) (ho : Origin (KernelEdges K) o) : RawReturn (KernelEdges K) e f o := by
  intro x z rx dx dz
  obtain ⟨⟨w,ws⟩,s⟩ := (read o (zero_axis ho) z).mpr dz
  obtain ⟨⟨u,us⟩,t⟩ := (read x rx o).mpr dx
  have constant : ConstantRow K o z := fun y => (l.2 o w y (.inl ho) z).mp (s w ws)
  exact ⟨o,u,t z constant,us⟩

#print axioms Displaced
#print axioms RawReturn
#print axioms OriginReading
#print axioms ReadsFrame
#print axioms HomogeneousTest
#print axioms LoosePlane.receives
#print axioms LoosePlane.self
#print axioms raw_active
#print axioms ReadsFrame.feedback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
