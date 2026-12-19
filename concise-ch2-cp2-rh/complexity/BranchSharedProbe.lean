import BranchOverlayReturn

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

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- A common positive unit probe is enough to match all two-sided
    responses. It fixes the returning table up to the two faces. -/
theorem branch_shared_probe (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    ∀ T, SameViews Q T →
      (∃ j, query Q e j T) ∧
      ∀ A, SameViews Q A →
        ((∃ j, query Q e j T ∧ query Q e j A) ↔ equal T A ∨ equal (cross T) A) ∧
        ((equal T A ∨ equal (cross T) A) ↔
          ∀ S, SameViews Q S → ∀ i j, query S i j T ↔ query S i j A) := by
  intro equal opposite cross query T t
  have q := views_self Q
  have first := branch_query w ee back face sq miss
  obtain ⟨j,h⟩ := (branch_target_cover w ee back face sq miss _ (views_product w.1 t t)).1
  have hit := ((first Q q e j).2.2 T t).mpr h
  refine ⟨⟨j,hit⟩,?_⟩
  intro A a
  obtain ⟨_,squares,faces⟩ := (branch_paired_reading w ee back face sq miss T t).2.2.2 A a
  have same := squares.symm.trans faces
  have all (p : equal T A ∨ equal (cross T) A) (S : X → X → Prop) (s : SameViews Q S) (i k : X) :
      query S i k T ↔ query S i k A := by
    have eq := same.mpr p
    have ask := (first S s i k).2.2
    exact (ask T t).trans (Iff.trans
      ⟨fun u x y => (u x y).trans (eq x y),fun u x y => (u x y).trans (eq x y).symm⟩ (ask A a).symm)
  have join (k : X) (p : query Q e k T) (r : query Q e k A) : equal T A ∨ equal (cross T) A := by
    have ask := (first Q q e k).2.2
    exact same.mp (fun x y => ((ask T t).mp p x y).symm.trans ((ask A a).mp r x y))
  refine ⟨⟨?_,fun p => ⟨j,hit,(all p Q q e j).mp hit⟩⟩,all,
    fun h => join j hit ((h Q q e j).mp hit)⟩
  rintro ⟨k,p,r⟩
  exact join k p r

#print axioms branch_shared_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
