import RHLocalKernels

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

/-- Separate coverage from the comparison of the before and after
    tables. The same name a occurs on both sides of the comparison. -/
theorem local_split_return :
    WholeReading Q e ↔
      (∀ x y, ∃ a, Contact.A Q e a ∧ Contact.Match Q x y e a) ∧
      (∀ x y, ∃ u v, Contact.Opposite (RawRead Q e) (RawRead Q e) u v ∧
        ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) := by
  constructor
  · intro h
    constructor
    · intro x y
      obtain ⟨_,_,_,⟨a,r⟩,eq⟩ := h x y
      exact ⟨a,(eq a).mpr r⟩
    intro x y
    obtain ⟨u,v,p,_,eq⟩ := h x y
    exact ⟨u,v,p,eq⟩
  rintro ⟨cover,back⟩ x y
  obtain ⟨a,report⟩ := cover x y
  obtain ⟨u,v,p,eq⟩ := back x y
  exact ⟨u,v,p,⟨a,(eq a).mp report⟩,eq⟩

/-- Once a comparison can be read, recovering its result is
    pointwise equality on every output name. -/
theorem local_reading_equal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (r : RawRead Q e x y a) :
    ∃ u v, Contact.Opposite (RawRead Q e) (RawRead Q e) u v ∧
      ∀ b, RawRead Q e x y b ↔ RawRead Q e v u b := by
  obtain ⟨u,v,opp,_,eq⟩ := raw_again sym loop run r
  exact ⟨u,v,opp,fun b => Iff.trans
    ⟨fun h => ⟨h.1,h.2.1⟩,fun h => raw_of_match sym loop run h.1 h.2⟩ (eq b)⟩

/-- Evaluation from either face is available. Exact return then
    compares the original tables with each possible result. -/
theorem local_table_return (s : rax_solution Q e K L) :
    ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      (∃ U V, Concise.ContactInput.observe R e U V) ∧
      ∀ U V, Concise.ContactInput.observe R e U V →
        (∀ x y a, K x y a ↔ U x y a) ∧ (∀ x y b, L x y b ↔ V x y b) := by
  intro R side
  have eq := hs_exact_repeat s R side
  refine ⟨⟨K,L,(eq K L).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩,?_⟩
  intro U V eval
  obtain ⟨k,l⟩ := (eq U V).mp eval
  exact ⟨fun x y a => (k x y a).symm,fun x y b => (l x y b).symm⟩

#print axioms local_split_return
#print axioms local_reading_equal
#print axioms local_table_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
