import BSzReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B n k l u x : X} {H I : X → Prop}

def BMoPart (Q : X → X → Prop) (e o A B n k : X) (C : X → Prop) (x : X) : Prop :=
  C x ∧ BPoFamily Q e o A B n k x

/-- Unless the test point is already in I, test the inclusion on the
    deeper side. The same secant recovers the original test in I. -/
theorem bmo_deep_test (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k) (nk : am_mul Q e o n k l)
    (left : BUClosed Q e o A B H) (right : BUClosed Q e o A B I)
    (hu : H u) (iu : I u) (pu : BPoFamily Q e o A B n k u)
    (miss : ¬ BPoFamily Q e o A B n l u) (hit : BMoPart Q e o A B n k H x) :
    I x ∨ ∃ z, BMoPart Q e o A B n l H z ∧ (I z → I x) := by
  rcases bin_layer_cases w prime (whole_mul w (.inl prime.1) hk nk) hit.2.1 with yes|no
  · exact .inr ⟨x,⟨hit.1,yes⟩,fun h => h⟩
  rcases hs_row_cases w x u with xu|ne
  · exact .inl (right.2.1 u x iu (am_rev xu))
  obtain ⟨a,pt⟩ := hit.2.1
  obtain ⟨b,other⟩ := pu.1
  obtain ⟨z,_,_,_,chord⟩ := bcu_secant w hA hB pt other ne
  obtain ⟨line,back⟩ := bcu_lines w chord
  have deep := (bin_cross w two prime hA hB hk ek nk hit.2 pu ne line).mpr
    ⟨fun h => (no h).elim,fun h => (miss h).elim⟩
  exact .inr ⟨z,⟨left.2.2 x u z hit.1 hu line,deep⟩,fun iz => right.2.2 z u x iz iu back⟩

/-- A common representative of the exact layer lets the next
    intersection detect both inclusion and witnessed strict inclusion. -/
theorem bmo_reflect (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k) (nk : am_mul Q e o n k l)
    (left : BUClosed Q e o A B H) (right : BUClosed Q e o A B I)
    (hu : H u) (iu : I u) (pu : BPoFamily Q e o A B n k u)
    (miss : ¬ BPoFamily Q e o A B n l u) :
    ((∀ x, BMoPart Q e o A B n k H x → BMoPart Q e o A B n k I x) ↔
      (∀ x, BMoPart Q e o A B n l H x → BMoPart Q e o A B n l I x)) ∧
    (BUProper (BMoPart Q e o A B n k H) (BMoPart Q e o A B n k I) ↔
      BUProper (BMoPart Q e o A B n l H) (BMoPart Q e o A B n l I)) := by
  have sub : ∀ x, BPoFamily Q e o A B n l x → BPoFamily Q e o A B n k x :=
    fun _ p => ⟨p.1,bin_layer_sub w prime hk nk p.2⟩
  have incl : (∀ x, BMoPart Q e o A B n k H x → BMoPart Q e o A B n k I x) ↔
      (∀ x, BMoPart Q e o A B n l H x → BMoPart Q e o A B n l I x) := by
    refine ⟨fun h x p => ⟨(h x ⟨p.1,sub x p.2⟩).1,p.2⟩,?_⟩
    intro h x p
    rcases bmo_deep_test w two prime hA hB hk ek nk left right hu iu pu miss p with
      ix|⟨z,q,back⟩
    · exact ⟨ix,p.2⟩
    exact ⟨back (h z q).1,p.2⟩
  refine ⟨incl,?_,?_⟩
  · rintro ⟨h,x,p,no⟩
    rcases bmo_deep_test w two prime hA hB hk ek nk right left iu hu pu miss p with
      hx|⟨z,q,back⟩
    · exact (no ⟨hx,p.2⟩).elim
    exact ⟨incl.mp h,z,q,fun hz => no ⟨back hz.1,p.2⟩⟩
  rintro ⟨h,x,p,no⟩
  exact ⟨incl.mpr h,x,⟨p.1,sub x p.2⟩,fun hx => no ⟨hx.1,p.2⟩⟩

#print axioms BMoPart
#print axioms bmo_deep_test
#print axioms bmo_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
