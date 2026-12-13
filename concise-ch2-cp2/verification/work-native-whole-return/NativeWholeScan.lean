import NativeWholePencil

/-! Use the full label orbit. Each measurement retains just those motions leaving all observations on that ray unchanged. -/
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

def Remain (Q : X → X → Prop) (G : (X → X → Prop) → Prop) (x : X) (D : X → X → Prop) :=
  G D ∧ QuietAt Q x D

def Scan (Q : X → X → Prop) (K : X → X → X → Prop)
    (A : X → X → X → X → Prop) (e o t : X) (F : (X → X → Prop) → Prop) (x u : X) :=
  ∀ P : ((X → X → Prop) → Prop) → X → X → Prop, P (Transport K) o t →
    (∀ H a b y v, P H a b → LabelOrbit K e y → Reversible Q H y → A a y b v →
      P (Remain Q H y) y v) → P F x u

def Surveyed (Q : X → X → Prop) (K : X → X → X → Prop)
    (A : X → X → X → X → Prop) (e o t u : X) :=
  ∃ F x, Scan Q K A e o t F x u ∧ Still Q F

theorem Scan.start : Scan Q K A e o t (Transport K) o t := fun _ init _ => init

theorem Scan.take (w : Scan Q K A e o t F x u)
    (r : LabelOrbit K e y) (h : Reversible Q F y) (g : A x y u v) :
    Scan Q K A e o t (Remain Q F y) y v :=
  fun P init step => step _ _ _ _ _ (w P init step) r h g

def ScanCases (Q : X → X → Prop) (K : X → X → X → Prop) (A : X → X → X → X → Prop)
    (o t : X) (F : (X → X → Prop) → Prop) (x u : X) :=
  (x=o ∧ u=t ∧ F=Transport K) ∨
  (Normal Q x ∧ A o x t u ∧ F=Remain Q (Transport K) x) ∨
  (∃ y v, Normal Q y ∧ Normal Q x ∧ Same Q y o x ∧ A o y t v ∧ A y x v u ∧ Still Q F)

theorem orbit_subset (p : Spine Q e f o) (a : Anchor Q e) (eq : Equivalent Q (KernelEdges K))
    (g : LabelOrbit K e x) : Normal Q x := by
  obtain ⟨D,m,ex⟩ := g
  have d : Bridge Q Q D := ⟨m.1,m.2.1,fun {x y u v} xu yv =>
    (eq x y).trans ((m.bridge.edge xu yv).trans (eq u v).symm)⟩
  exact normal_image d ex (normal_axes p a).1

theorem Scan.classify (p : Spine Q e f o) (a : Anchor Q e) (eq : Equivalent Q (KernelEdges K))
    (w : Scan Q K A e o t F x u) : ScanCases Q K A o t F x u := by
  apply w (ScanCases Q K A o t) (.inl ⟨rfl,rfl,rfl⟩)
  rintro H k b y v prev visit turn move
  have n := orbit_subset p a eq visit
  have ny := normal_live p n
  rcases prev with ⟨rfl,rfl,rfl⟩ | ⟨l,first,rfl⟩ | ⟨_,_,_,_,_,_,_,done⟩
  · exact .inr (.inl ⟨n,move,rfl⟩)
  · have nk := normal_live p l
    obtain ⟨_,_,⟨_,q⟩,yz,neg⟩ := turn
    have r := quiet_perp p nk q yz neg
    exact .inr (.inr ⟨_,_,l,n,r,first,move,fun _ ⟨⟨_,s⟩,d⟩ _ _ m => quiet_pair p nk ny r s d m⟩)
  exact (done.blocks p ny turn).elim

#print axioms Remain
#print axioms Scan
#print axioms Surveyed
#print axioms Scan.start
#print axioms Scan.take
#print axioms ScanCases
#print axioms orbit_subset
#print axioms Scan.classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
