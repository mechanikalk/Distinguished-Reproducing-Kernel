import NativeProjectiveBalanceExtension

/-! Read the two distinguished labels directly from constant rows. Expansion takes no chosen point or operation as an argument. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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

def BinaryLabel (K : X → X → X → Prop) (z : X) :=
  ∃ u v, ConstantRow K u v ∧ (z=u ∨ z=v)

def Extract (K : X → X → X → Prop) := Filtered K (BinaryLabel K)

def Expand (K : X → X → X → Prop) (x y z : X) :=
  ∀ e f o, Frame K e f o → ConstantRow K o e → Walk K e f o x y z

def Markable (K : X → X → X → Prop) :=
  ∃ e f o, Frame K e f o ∧ ConstantRow K o e

def Recovered (K : X → X → X → Prop) :=
  ∃ e f o, Fixed K e f o

theorem Admits.label (d : Admits K e f o) (z : X) :
    BinaryLabel K z ↔ z=o ∨ z=e := by
  constructor
  · rintro ⟨_,_,row,h⟩
    obtain ⟨rfl,rfl⟩ := d.input.sound.constant _ row
    exact h
  · exact fun h => ⟨_,_,d.input.sound.row,h⟩

theorem Admits.markable (d : Admits K e f o) : Markable K :=
  ⟨_,_,_,d.1,d.input.sound.row⟩

theorem Admits.expand (d : Admits K e f o) : Agree (Expand K) (Walk K e f o) := by
  intro x y z
  refine ⟨fun h => h _ _ _ d.1 d.input.sound.row,?_⟩
  intro w a b c f' r
  obtain ⟨rfl,rfl⟩ := d.input.sound.constant _ r
  exact (walk_scan f' d.anchor x y z).mpr ((walk_scan d.1 d.anchor x y z).mp w)

theorem Admits.returned (d : Admits K e f o) : Agree (Expand K) (Reread K) :=
  fun x y z => (d.expand x y z).trans (d.agree x y z)

theorem recovered_iff : Recovered K ↔ Markable K ∧ Agree K (Expand K) := by
  constructor
  · rintro ⟨_,_,_,d⟩
    exact ⟨d.admits.markable,fun x y z => (d.2 x y z).trans (d.admits.expand x y z).symm⟩
  · rintro ⟨⟨e,f,o,m,r⟩,h⟩
    have d : Admits K e f o := ⟨m,fun x y z k => (h x y z).mp k _ _ _ m r⟩
    exact ⟨e,f,o,m,fun x y z => (h x y z).trans (d.expand x y z)⟩

#print axioms BinaryLabel
#print axioms Extract
#print axioms Expand
#print axioms Markable
#print axioms Recovered
#print axioms Admits.label
#print axioms Admits.markable
#print axioms Admits.expand
#print axioms Admits.returned
#print axioms recovered_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
