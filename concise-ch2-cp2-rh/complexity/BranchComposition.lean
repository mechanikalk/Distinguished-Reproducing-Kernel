import BranchMixed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Two products agree before taking preimages. After any choices of
    preimages their products disagree at the original positive diagonal.
    No assignment of preimages can preserve all composition equations. -/
theorem branch_obstruction (ee : Q e e)
    (miss : ¬ Links K e e) (k : SameViews Q (Links K))
    (kk : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    ¬ ∃ F : (X → X → Prop) → X → X → Prop,
      (∀ R, SameViews Q R → root R (F R)) ∧
      ∀ R S T, SameViews Q R → SameViews Q S → SameViews Q T →
        (∀ i j, ReadThrough Q R S i j ↔ T i j) →
        ∀ i j, ReadThrough Q (F R) (F S) i j ↔ F T i j := by
  intro root
  rintro ⟨F,pick,product⟩
  have q := views_self Q
  have qq : ∀ i j, ReadThrough Q Q Q i j ↔ Q i j :=
    fun i j => views_through q (i:=i) (fun _ => Iff.rfl)
  have pos := (product Q Q Q q q q qq e e).mp (((pick Q q).2 e e).mpr ee)
  exact miss (((pick _ k).2 e e).mp ((product _ _ _ k k q kk e e).mpr pos))

/-- Both alternatives exist for every table with the original views.
    They can be distinguished by a mixed product even though no
    intervening table in the original test can tell them apart. -/
theorem branch_composition (w : rw_marked Q e o f M D P) (ee : Q e e)
    (miss : ¬ Links K e e)
    (row : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (kk : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    (∀ R, SameViews Q R →
      (∃ S T, root R S ∧ root R T ∧ ¬ (∀ i j, S i j ↔ T i j) ∧
        ∀ U, root R U → (∀ i j, S i j ↔ U i j) ∨ (∀ i j, T i j ↔ U i j)) ∧
      ∀ S T, root R S → root R T →
        ((∀ i j, ReadThrough Q S T i j ↔ R i j) ↔ (∀ i j, S i j ↔ T i j)) ∧
        ((∀ i j, ReadThrough Q S T i j ↔ ReadThrough Q R (Links K) i j) ↔
          ¬ (∀ i j, S i j ↔ T i j))) ∧
    ¬ ∃ F : (X → X → Prop) → X → X → Prop,
      (∀ R, SameViews Q R → root R (F R)) ∧
      ∀ R S T, SameViews Q R → SameViews Q S → SameViews Q T →
        (∀ i j, ReadThrough Q R S i j ↔ T i j) →
        ∀ i j, ReadThrough Q (F R) (F S) i j ↔ F T i j := by
  intro root
  refine ⟨?_,branch_obstruction ee miss (branch_compact w row) kk⟩
  intro R r
  obtain ⟨x,axis,live,ex,test⟩ := branch_lift w ee r
  refine ⟨?_,fun _ _ a b => branch_mixed w row r ex live a.1 a.2 b.1 b.2⟩
  have alt := (branch_alternatives w ee x axis (supply x axis)).2
  obtain ⟨_,S,T,_,_,s,h,_,_,_,diff,all⟩ := alt.resolve_left (fun no => live no.1)
  exact ⟨S,T,(test S).mp s,(test T).mp h,diff,fun U u => all U ((test U).mpr u)⟩

#print axioms branch_obstruction
#print axioms branch_composition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
