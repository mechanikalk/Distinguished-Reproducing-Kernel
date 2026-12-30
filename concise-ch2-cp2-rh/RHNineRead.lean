import RHNineTable

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

namespace Nine


variable {s : Bool} {x y k t : Pt}

/-- Nonparallel directions have a common contact. The witness uses
    the determinant, whose nonzero values here are self-inverse. -/
def meet (s : Bool) (k t : Pt) :=
  scale (times (target s) (dot t (turn k))) (add (turn k) (scale .m (turn t)))

theorem contact_cases (s : Bool) (k t : Pt) :
    k=O ∨ t=O ∨ k=t ∨ t=scale .m k ∨
    (dot k (meet s k t) = target s ∧ dot t (meet s k t) = target s) := by
  rcases k with ⟨a,b⟩
  rcases t with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases s <;> decide

theorem nine_along (nk : k ≠ O) (h : Contact.A (Links (table s)) k t) :
    t=O ∨ k=t ∨ t=scale .m k := by
  rcases h with row|apart
  · exact .inr (.inl (nine_row.mp ((Contact.whole (Links (table s)) t k).mp row)).symm)
  rcases (contact_cases s k t).resolve_left nk with a|b|c|⟨p,q⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr c)
  exact (apart ⟨_,nine_link.mpr p,nine_link.mpr q⟩).elim

theorem nine_read (nk : k ≠ O) : E s k x y ↔ dot k x = dot k y := by
  refine ⟨read_dot,?_⟩
  intro eq t ht
  have d : dot x k = dot y k := (dot_comm x k).trans (eq.trans (dot_comm k y))
  have c : dot x t = dot y t := by
    rcases nine_along nk ht with rfl|rfl|rfl
    · exact (dot_comm x O).trans (dot_comm y O).symm
    · exact d
    exact (dot_scale x .m k).trans ((congrArg neg d).trans (dot_scale y .m k).symm)
  exact nine_link.trans (Iff.trans ⟨fun h => c.symm.trans h,fun h => c.trans h⟩ nine_link.symm)

theorem nine_i : E s I x y ↔ x.1=y.1 :=
  (nine_read (by decide : I ≠ O)).trans
    ⟨fun h => (dot_i x).symm.trans (h.trans (dot_i y)),
     fun h => (dot_i x).trans (h.trans (dot_i y).symm)⟩

theorem nine_j : E s J x y ↔ x.2=y.2 := nine_read (by decide : J ≠ O)

theorem nine_d : E s D x y ↔ plus x.1 x.2 = plus y.1 y.2 :=
  nine_read (by decide : D ≠ O)

theorem nine_full : CalFull (E s) x ↔ x=O := by
  constructor
  · intro test
    rcases Decidable.em (x=O) with h|nx
    · exact h
    have eq : E s x (turn x) O := (nine_read nx).mpr
      ((perpendicular x).trans (dot_comm x O).symm)
    exact (turn_zero x).mp (nine_row.mp (test _ _ eq))
  rintro rfl u v h
  apply (Contact.whole (Links (table s)) u v).mp
  exact fun t => h t (.inr (fun ⟨a,oa,_⟩ =>
    (show F.z ≠ target s from by cases s <;> decide) (nine_link.mp oa)))

theorem nine_blank : CalBlank (CalAxis (E s)) x ↔ x=O := by
  constructor
  · intro h
    have cover := fun u v (q : E s x u v) => show u=v from
      Prod.ext (nine_i.mp (((h I).resolve_left (fun k =>
        (show I ≠ O from by decide) (nine_full.mp k))) u v q))
        (nine_j.mp (((h J).resolve_left (fun k =>
        (show J ≠ O from by decide) (nine_full.mp k))) u v q))
    exact nine_full.mp (show CalFull (E s) x from fun u v q =>
      nine_row.mpr (cover u v q))
  exact fun eq _ => .inr (fun u v h => (nine_full.mpr eq) u v h _)

#print axioms meet
#print axioms contact_cases
#print axioms nine_along
#print axioms nine_read
#print axioms nine_i
#print axioms nine_j
#print axioms nine_d
#print axioms nine_full
#print axioms nine_blank
end Nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
