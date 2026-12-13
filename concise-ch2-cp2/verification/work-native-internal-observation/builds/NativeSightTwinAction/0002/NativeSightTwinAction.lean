import NativePencilBook

/-! A transport fixing both marks and moving even one point must conjugate the entire grid. -/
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

variable {D : X → X → Prop}

def SightMotion (L : X → X → X → Prop) (e f : X) (g : X → X) :=
  (∀ {x y}, g x = g y → x=y) ∧ (∀ y, ∃ x, g x=y) ∧
    g e=e ∧ g f=f ∧ (∃ x, x ≠ g x) ∧ ∀ x y z, L x y z ↔ L (g x) (g y) z

def SightSymmetry (L : X → X → X → Prop) (e f : X) :=
  ∃ g, SightMotion L e f g

theorem sight_row_graph (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    RowGraph Q e f o L := by
  have h := d.1.geometry
  have c : Abelian Q e f := (dilation_abelian h.spine h.anchor).mp d.2
  exact (shear_graph h.spine h.anchor c).mp
    ((projection_table h.spine h.anchor c).mp ((pencil_measure h.spine).mp v))

theorem sight_moved_axis (p : Spine Q e f o) (b : Bridge Q Q D)
    (de : D e e) (df : D f f) (m : ∃ x y, D x y ∧ x≠y) :
    ∃ i j, Radial Q e i ∧ D i j ∧ i≠j := by
  obtain ⟨x,y,xy,ne⟩ := m
  obtain ⟨a,b',k⟩ := p.cover x
  obtain ⟨u,l⟩ := b.ray de k.1
  obtain ⟨w,r⟩ := b.ray de k.2.1
  rcases axis_split p k.1 l.2.2 with eq|n
  · refine ⟨b',w,k.2.1,r.1,?_⟩
    intro eq'
    have h := b.grid de df l r xy k
    subst u
    subst w
    exact p.thin (p.labels k h) ne
  exact ⟨a,u,k.1,l.1,n⟩

theorem sight_transport_twin (d : DualTests Q e f o) (v : PencilMeasure Q e f o L)
    (t : Transport L D) (de : D e e) (df : D f f) (m : ∃ x y, D x y ∧ x≠y) :
    (∃ i j, Adjoint Q e f i j ∧ i≠j) ∧ ∀ {x y}, D x y → Twin Q e f x y := by
  have h := d.1.geometry
  have p := h.spine
  have c : Abelian Q e f := (dilation_abelian p h.anchor).mp d.2
  have graph := sight_row_graph d v
  have b := reading_bridge h graph t
  obtain ⟨i,j,ri,ij,ne⟩ := sight_moved_axis p b de df m
  have a := (axial_branch h graph c t de ri ij).resolve_left ne
  have flip : ∀ {x y}, Radial Q e x → D x y → Adjoint Q e f x y :=
    (axial_action h graph c a ne t de).resolve_left (fun fixed => ne (fixed ri ij))
  refine ⟨⟨i,j,a,ne⟩,?_⟩
  intro x y xy
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,l⟩ := b.ray de g.1
  obtain ⟨_,r⟩ := b.ray de g.2.1
  exact ⟨_,_,_,_,g,b.grid de df l r xy g,flip g.1 l.1,flip g.2.1 r.1⟩

#print axioms SightMotion
#print axioms SightSymmetry
#print axioms sight_row_graph
#print axioms sight_moved_axis
#print axioms sight_transport_twin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
