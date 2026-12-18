import RHReadingRaw
import RHContactRadial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


theorem raw_self : Contact.Match Q x y x y :=
  fun _ _ p _ _ xi xj => sc_row (repeat_paired.mp p) xi xj y

theorem raw_flip (h : Contact.Match Q x y u v) : Contact.Match Q u v x y :=
  fun _ _ p _ _ ui xj => (h _ _ p _ _ xj ui).symm

theorem raw_chain (l : Contact.Match Q x y u v) (r : Contact.Match Q u v a b) :
    Contact.Match Q x y a b := by
  intro H G p i j xi aj
  obtain ⟨t,ut⟩ := p.1.1 u
  exact (l H G p i t xi ut).trans (r H G p t j ut aj)

/-- A matching reference name carries its own evidence of detection
    once the direction reproduces. -/
theorem raw_of_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a)
    (m : Contact.Match Q x y e a) : RawRead Q e x y a := by
  refine ⟨ea,m,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨H,G,p,ha⟩
  · exact .inl z
  obtain ⟨t,et⟩ := p.2.1.1 e
  obtain ⟨i,xi⟩ := p.2.1.1 x
  have pair := repeat_paired.mpr (sc_swap sym p)
  exact .inr ⟨G,H,i,pair,xi,(m G H pair i t xi et).mpr (sym _ _ ((p.2.2 ha et).mp loop))⟩

/-- Reference cells test all names in their own direction. -/
theorem raw_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (m : Contact.Match Q e x e y) :
    Contact.Agree Q e x y := by
  intro t et
  rcases contact_reach sym loop run (frame_direction.mp et) with z|⟨_,_,p,h⟩
  · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
  have w := m _ _ (repeat_paired.mpr p) t t h h
  exact ⟨fun q => sym _ _ (w.mp (sym _ _ q)),fun q => sym _ _ (w.mpr (sym _ _ q))⟩

#print axioms raw_self
#print axioms raw_flip
#print axioms raw_chain
#print axioms raw_of_match
#print axioms raw_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
