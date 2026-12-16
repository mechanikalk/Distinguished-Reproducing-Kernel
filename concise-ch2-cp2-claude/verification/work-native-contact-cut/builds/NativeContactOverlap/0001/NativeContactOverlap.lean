import NativeContactArithmetic

/-! With one measurement graph in common, any shared incident pair suffices for full agreement. Every incidence has a label absent on a whole row. -/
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

theorem cut_overlap (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (g : FactorGeometry P a i j) (w : RowGraph P a i j A) (c : Q r s) (d : P r s) :
    Equivalent Q P ∧ e=a ∧ o=j := by
  have k := cut_frame h v c
  have b := cut_frame g w d
  exact ⟨fun x y => (k.1 x y).symm.trans (b.1 x y),
    ((cut_marks g w d _).1).mp k.2.1,((cut_marks g w d _).2).mp (((cut_marks h v c _).2).mpr rfl)⟩

theorem contact_missing (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (c : Q x y) : Flow.Contact A x y := by
  have t := measurement_values (A:=A) h (endpoint_contact h c)
  rcases v with u|u
  · have b := (t.1 u e).mpr rfl
    exact ⟨e,b,⟨_,_,b⟩,o,fun z k => h.spine.origin z
      ((endpoint_quadrance h).mp ((u o z e).mp k))⟩
  have b := (t.2 u o).mpr rfl
  exact ⟨o,b,⟨_,_,b⟩,o,fun z k => h.spine.origin z
    ((endpoint_spread h).mp ((u o z o).mp k))⟩

theorem cut_exists (h : FactorGeometry Q e f o) : ∃ r s, Q r s := by
  obtain ⟨_,_,_,_,_,v⟩ := h.anchor
  exact ⟨_,_,v⟩

def SingleMissing (A : X → X → X → Prop) :=
  ∀ u v, Flow.Missing A u → Flow.Missing A v → u=v

theorem missing_exact (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) :
    SingleMissing A ↔ Equivalent (Flow.Contact A) Q := by
  constructor
  · intro m x y
    refine ⟨?_,contact_missing h v⟩
    rintro ⟨a,k,t⟩
    obtain ⟨r,s,c⟩ := cut_exists h
    obtain ⟨b,j,g⟩ := contact_missing h v c
    exact (contact_cut h v c x y).mp ⟨b,j,m a b t g ▸ k⟩
  rintro eq a b u w
  obtain ⟨r,s,k⟩ := u.1
  obtain ⟨x,y,l⟩ := w.1
  have r₀ := (eq r s).mp ⟨_,k,u⟩
  have x₀ := (eq x y).mp ⟨_,l,w⟩
  have t := measurement_values (A:=A) h (endpoint_contact h r₀)
  have j := measurement_values (A:=A) h (endpoint_contact h x₀)
  rcases v with p|p
  · exact ((t.1 p _).mp k).trans ((j.1 p _).mp l).symm
  exact ((t.2 p _).mp k).trans ((j.2 p _).mp l).symm

#print axioms cut_overlap
#print axioms contact_missing
#print axioms cut_exists
#print axioms SingleMissing
#print axioms missing_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
