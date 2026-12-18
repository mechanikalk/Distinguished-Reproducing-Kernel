import RHReadingAxis
import RHReadingEcho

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


/-- A complete report at one cell suffices to reproduce all its
    answers, including their names, by comparing opposite outputs. -/
theorem raw_again (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (read : RawRead Q e x y a) :
    ∃ u v, Contact.Opposite (RawRead Q e) (RawRead Q e) u v ∧ RawRead Q e v u a ∧
      ∀ b, (Contact.A Q e b ∧ Contact.Match Q x y e b) ↔ RawRead Q e v u b := by
  obtain ⟨p,q,u,v,pq,qp,vu⟩ := ((raw_reproduce sym loop).mp run a).mp read.1
  have m := raw_chain read.2.1 (raw_flip vu.2.1)
  exact ⟨u,v,⟨p,q,.inl ⟨pq,qp⟩⟩,vu,fun _ =>
    ⟨fun b => raw_of_match sym loop run b.1 (raw_chain (raw_flip m) b.2),
      fun b => ⟨b.1,raw_chain m b.2.1⟩⟩⟩

/-- The older return law compares reported labels. On the intrinsic
    table, covering the reference direction and returning those
    comparisons is equivalent to reproduction. -/
theorem raw_return (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    Contact.Reproduce Q e ↔
      (∀ a, Contact.A Q e a → ∃ x y, RawRead Q e x y a) ∧
      Contact.Return (RawRead Q e) (RawRead Q e) := by
  refine ⟨?_,fun h => raw_echo sym loop h.1 h.2⟩
  intro run
  refine ⟨fun a ea => ⟨e,a,raw_of_match sym loop run ea raw_self⟩,?_⟩
  rintro x y ⟨_,_,hx⟩ ⟨_,_,hy⟩
  have ex := Or.elim hx (fun h => h.1) (fun h => h.1)
  have ey := Or.elim hy (fun h => h.1) (fun h => h.1)
  obtain ⟨a,read⟩ := raw_axis_total sym loop run ex ey
  obtain ⟨u,v,p,vu,_⟩ := raw_again sym loop run read
  exact ⟨u,v,p,⟨a,read,.inr vu⟩,⟨a,read,.inr vu⟩⟩

/-- Compare each cell with the two outputs of a single cell in
    opposite orders. Require exactly the same reference readings
    for all names and at least one actual answer. -/
def WholeReading (Q : X → X → Prop) (e : X) :=
  let T := RawRead Q e
  ∀ x y, ∃ u v, Contact.Opposite T T u v ∧ (∃ a, T v u a) ∧
    ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ T v u a

/-- The extra content of requiring exact return on every input is
    precisely availability of a reading at every cell. -/
theorem raw_whole (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    WholeReading Q e ↔ Contact.Reproduce Q e ∧ ∀ x y, ∃ a, RawRead Q e x y a := by
  constructor
  · intro all
    have run : Contact.Reproduce Q e := by
      apply (raw_reproduce sym loop).mpr
      intro a
      refine ⟨?_,fun ⟨_,_,_,_,_,_,v⟩ => v.1⟩
      intro ea
      obtain ⟨u,v,⟨p,q,pair⟩,_,eq⟩ := all e a
      obtain ⟨pq,qp⟩ := Or.elim pair (fun h => h) (fun h => h)
      exact ⟨p,q,u,v,pq,qp,(eq a).mp ⟨ea,raw_self⟩⟩
    refine ⟨run,?_⟩
    intro x y
    obtain ⟨_,_,_,⟨a,h⟩,eq⟩ := all x y
    exact ⟨a,raw_of_match sym loop run h.1 ((eq a).mpr h).2⟩
  rintro ⟨run,total⟩ x y
  obtain ⟨a,read⟩ := total x y
  obtain ⟨u,v,p,vu,eq⟩ := raw_again sym loop run read
  exact ⟨u,v,p,⟨a,vu⟩,eq⟩

#print axioms raw_again
#print axioms raw_return
#print axioms WholeReading
#print axioms raw_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
