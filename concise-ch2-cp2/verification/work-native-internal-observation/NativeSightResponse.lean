import NativeSightScan
import NativeSightExchange
import NativeSightColumn

/-! An unmarked input proposes all readings of its constant rows. Compare literal outputs and the outputs after indistinguishable positions or realized labels are exchanged. -/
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

def Links (K : X → X → X → Prop) (x y : X) := KernelEdges K x y ∨ KernelEdges K y x

def Swing (K : X → X → X → Prop) (e f o : X) :=
  ∀ x, Same (Links K) e e x → ∃ z, LabelOrbit K f z ∧ Same (Links K) z o x

def Window (K : X → X → X → Prop) (e f o : X) :=
  let Q := Links K
  ConstantRow K o e ∧ Origin Q o ∧ Same Q f o e ∧
    (∀ x, ∃ z, K x e z) ∧ ColumnAccess Q e o ∧ SwapAccess Q e f ∧ Swing K e f o

def Variation (K : X → X → X → Prop) (e f x y : X) :=
  Role K x y ∨ (Same (Links K) e x y ∧ Same (Links K) f x y)

def Rereading (K : X → X → X → Prop) (e f : X) (L : X → X → X → Prop) (x y z : X) :=
  ∃ u v, Variation K e f x u ∧ Variation K e f y v ∧ L u v z

def Reply (K L : X → X → X → Prop) :=
  ∃ e f o, Window K e f o ∧
    let C := SightRead (Links K) K e f o
    (L=C ∨ L=Rereading K e f C)

def Reflects (K : X → X → X → Prop) := MatchesAll K (Reply K)

theorem links_swap : Links K x y → Links K y x := Or.symm

theorem Transport.links (d : Transport K D) : Bridge (Links K) (Links K) D :=
  ⟨d.1,d.2.1,fun h k => or_congr (d.bridge.edge h k) (d.bridge.edge k h)⟩

theorem Window.live (w : Window K e f o) : Populated K := ⟨o,e,e,w.1 e⟩

theorem reply_seed (K : X → X → X → Prop) : ∀ L, Reply K L → Populated K :=
  fun _ ⟨_,_,_,w,_⟩ => w.live

theorem Reflects.live (m : Reflects K) : Populated K :=
  MatchesAll.live m (reply_seed K)

theorem Reflects.window (m : Reflects K) : ∃ e f o, Window K e f o := by
  obtain ⟨_,_,_,k⟩ := m.live
  obtain ⟨_,⟨_,_,_,w,_⟩,_⟩ := MatchesAll.member m k
  exact ⟨_,_,_,w⟩

theorem Reflects.read (m : Reflects K) (w : Window K e f o) :
    Agree K (SightRead (Links K) K e f o) :=
  MatchesAll.same m (L:=SightRead (Links K) K e f o) ⟨e,f,o,w,.inl rfl⟩

theorem Reflects.repeat (m : Reflects K) (w : Window K e f o) :
    Agree K (Rereading K e f (SightRead (Links K) K e f o)) :=
  MatchesAll.same m (L:=Rereading K e f (SightRead (Links K) K e f o)) ⟨e,f,o,w,.inr rfl⟩

theorem Reflects.propositions (m : Reflects K)
    (P : (X → X → X → Prop) → Prop) (stable : ∀ A B, Agree A B → P A → P B) :
    P K ↔ ∀ L, Reply K L → P L :=
  MatchesAll.propositions m (reply_seed K) P stable

#print axioms Links
#print axioms Swing
#print axioms Window
#print axioms Variation
#print axioms Rereading
#print axioms Reply
#print axioms Reflects
#print axioms links_swap
#print axioms Transport.links
#print axioms Window.live
#print axioms reply_seed
#print axioms Reflects.live
#print axioms Reflects.window
#print axioms Reflects.read
#print axioms Reflects.repeat
#print axioms Reflects.propositions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
