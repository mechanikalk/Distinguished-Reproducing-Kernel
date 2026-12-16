import NativePolarReturnCorner

/-! The coordinate-pair construction is the greatest such symmetry. Every witness has exactly the same action on incidence rows. -/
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

def Enlarge (Q D : X → X → Prop) (x y : X) := ∃ z, D x z ∧ SameRow Q z y

def ReturnGraph (Q : X → X → Prop) (e f o x y : X) :=
  ∃ D, ReturnsCorner Q e f o D ∧ D x y

theorem inside (dx : D x y) : Enlarge Q D x y := ⟨y,dx,fun _ => Iff.rfl⟩

theorem enlarged_bridge (p : Spine Q e f o) (d : Bridge Q Q D) :
    Bridge Q Q (Enlarge Q D) := by
  refine ⟨fun x => (d.left x).imp fun _ v => inside v,fun y => (d.right y).imp fun _ v => inside v,?_⟩
  rintro x y u v ⟨a,g,r⟩ ⟨b,k,s⟩
  exact (d.edge g k).trans ((r b).trans ⟨fun h => p.symmetric ((s u).mp (p.symmetric h)),
    fun h => p.symmetric ((s u).mpr (p.symmetric h))⟩)

theorem ReturnsCorner.twin (p : Spine Q e f o) (h : ReturnsCorner Q e f o D)
    (dx : D x y) : Twin Q e f x y := by
  have d := h.1.1
  have m := enlarged_bridge p d
  obtain ⟨_,df⟩ := d.left f
  have sf : Enlarge Q D f f := ⟨_,df,fun z => (h.other p df z).symm⟩
  have de := h.unit p
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨u,au,_,ru⟩ := d.ray de g.1
  obtain ⟨v,bv,_,rv⟩ := d.ray de g.2.1
  exact ⟨_,_,_,_,g,m.grid (inside de) sf ⟨inside au,g.1,ru⟩ ⟨inside bv,g.2.1,rv⟩
    (inside dx) g,h.1.adjoint p (h.start p).2.2 g.1 au,h.1.adjoint p (h.start p).2.2 g.2.1 bv⟩

theorem twin_return (s : Start Q e f o) : ReturnsCorner Q e f o (Twin Q e f) := by
  have p := s.1.spine
  obtain ⟨k,c⟩ := p.corner
  have g := Incidence.corner_grid c
  exact ⟨⟨twin_bridge p s.2.1,twin_contact p s.2.2⟩,k,k,c,c,_,_,_,_,g,g,adjoint_unit p,adjoint_unit p⟩

theorem return_graph (s : Start Q e f o) (x y : X) : ReturnGraph Q e f o x y ↔ Twin Q e f x y :=
  ⟨fun ⟨_,h,g⟩ => h.twin s.1.spine g,fun h => ⟨_,twin_return s,h⟩⟩

theorem ReturnsCorner.enlarge (p : Spine Q e f o) (h : ReturnsCorner Q e f o D) (x y : X) :
    Enlarge Q D x y ↔ Twin Q e f x y := by
  constructor
  · rintro ⟨z,d,r⟩
    obtain ⟨_,_,_,_,l,g,b,c⟩ := h.twin p d
    obtain ⟨_,_,gy⟩ := p.cover y
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g gy r
    exact ⟨_,_,_,_,l,gy,b,c⟩
  intro k
  obtain ⟨_,v⟩ := h.1.1.left x
  exact ⟨_,v,(h.twin p v).same p k⟩

#print axioms Enlarge
#print axioms ReturnGraph
#print axioms inside
#print axioms enlarged_bridge
#print axioms ReturnsCorner.twin
#print axioms twin_return
#print axioms return_graph
#print axioms ReturnsCorner.enlarge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
