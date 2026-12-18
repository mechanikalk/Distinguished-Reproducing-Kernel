import RHLocalEquality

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


/-- The two opposite outputs already lie on the reference direction.
    Comparison on that direction supplies a value. No coverage clause. -/
theorem self_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (equal : ∀ x y, ∃ u v, Contact.Opposite (RawRead Q e) (RawRead Q e) u v ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    WholeReading Q e := by
  have run : Contact.Reproduce Q e := by
    apply (raw_reproduce sym loop).mpr
    intro a
    refine ⟨?_,fun ⟨_,_,_,_,_,_,r⟩ => r.1⟩
    intro ea
    obtain ⟨u,v,⟨p,q,h⟩,eq⟩ := equal e a
    obtain ⟨pq,qp⟩ := Or.elim h (fun t => t) (fun t => t)
    exact ⟨p,q,u,v,pq,qp,(eq a).mp ⟨ea,raw_self⟩⟩
  intro x y
  obtain ⟨u,v,⟨p,q,h⟩,eq⟩ := equal x y
  obtain ⟨pq,qp⟩ := Or.elim h (fun t => t) (fun t => t)
  exact ⟨u,v,⟨p,q,h⟩,raw_axis_total sym loop run qp.1 pq.1,eq⟩

/-- In the returned comparison the reference answer is precisely the
    original contact in the opposite order. The identity test recovers
    symmetry and self-contact. No input supplies a separate reading. -/
theorem self_return_iff :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e := by
  constructor
  · intro back
    have unit (x y : X) : Q y x ↔ Contact.Match Q x y e e := by
      obtain ⟨_,_,_,_,_,_,same,eq⟩ := back x y
      exact same.trans ((eq e).symm.trans
        ⟨And.right,fun h => ⟨.inl (fun _ => Iff.rfl),h⟩⟩)
    have loop : Q e e := (unit e e).mpr raw_self
    have sym : ∀ x y, Q x y → Q y x := fun x y xy =>
      ((unit y x).mp xy Eq Eq (repeat_paired.mpr (sc_refl Q)) y e rfl rfl).mpr loop
    refine ⟨sym,loop,self_total sym loop ?_⟩
    intro x y
    obtain ⟨p,q,u,v,pq,qp,_,eq⟩ := back x y
    exact ⟨u,v,⟨p,q,.inl ⟨pq,qp⟩⟩,eq⟩
  rintro ⟨sym,loop,whole⟩ x y
  obtain ⟨u,v,⟨p,q,h⟩,_,eq⟩ := whole x y
  obtain ⟨pq,qp⟩ := Or.elim h (fun t => t) (fun t => t)
  refine ⟨p,q,u,v,pq,qp,?_,eq⟩
  have run := ((raw_whole sym loop).mp whole).1
  exact ((local_unit whole).mpr ⟨sym,loop⟩ y x).trans (Iff.trans
    ⟨fun r => ⟨r.1,r.2.1⟩,fun r => raw_of_match sym loop run r.1 r.2⟩ (eq e))

#print axioms self_total
#print axioms self_return_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
