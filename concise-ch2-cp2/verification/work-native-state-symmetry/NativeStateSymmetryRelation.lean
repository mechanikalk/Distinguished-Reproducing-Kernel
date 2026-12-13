import NativeStateSymmetryBase

/-! A relation covering both copies of the point carrier can express an exact correspondence between two ternary tables. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Covers (D : X → X → Prop) := (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y)

def Corresponds (D : X → X → Prop) (K L : X → X → X → Prop) := Covers D ∧ Carries D K L

theorem Covers.swap (c : Covers D) : Covers (Reverse D) := ⟨c.2,c.1⟩

theorem Corresponds.swap (h : Corresponds D K L) : Corresponds (Reverse D) L K :=
  ⟨h.1.swap,Carries.reverse (D:=D) (K:=K) (L:=L) h.2⟩

theorem Covers.exists_iff (d : Covers D) {H G : X → Prop}
    (t : ∀ {x u}, D x u → (H x ↔ G u)) : (∃ x, H x) ↔ ∃ u, G u := by
  constructor
  · rintro ⟨x,v⟩
    obtain ⟨u,h⟩ := d.1 x
    exact ⟨u,(t h).mp v⟩
  · rintro ⟨u,v⟩
    obtain ⟨x,h⟩ := d.2 u
    exact ⟨x,(t h).mpr v⟩

theorem Covers.all_iff (d : Covers D) {H G : X → Prop}
    (t : ∀ {x u}, D x u → (H x ↔ G u)) : (∀ x, H x) ↔ ∀ u, G u := by
  constructor
  · intro a u
    obtain ⟨x,h⟩ := d.2 u
    exact (t h).mp (a x)
  · intro a x
    obtain ⟨u,h⟩ := d.1 x
    exact (t h).mpr (a u)

theorem Corresponds.rows (c : Corresponds D K L) (dx : D x u) (dz : D z w) :
    ConstantRow K x z ↔ ConstantRow L u w :=
  c.1.all_iff fun dy => c.2 dx dy dz

theorem Corresponds.edges (c : Corresponds D K L) : Bridge (KernelEdges K) (KernelEdges L) D :=
  ⟨c.1.1,c.1.2,fun dx dy => c.1.exists_iff fun dz => c.1.exists_iff fun dw =>
    and_congr (c.2 dx dy dz) (c.rows dz dw)⟩

theorem Corresponds.residue (c : Corresponds D K L) :
    Corresponds D (Residue K) (Residue L) :=
  ⟨c.1,fun dx dy dz => and_congr (c.2 dx dy dz) (or_congr
    (c.1.exists_iff fun dw => c.rows dz dw) (c.rows dx dz))⟩

#print axioms Covers
#print axioms Corresponds
#print axioms Covers.swap
#print axioms Corresponds.swap
#print axioms Covers.exists_iff
#print axioms Covers.all_iff
#print axioms Corresponds.rows
#print axioms Corresponds.edges
#print axioms Corresponds.residue
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
