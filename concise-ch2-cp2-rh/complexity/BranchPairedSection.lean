import BranchCheckDifference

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

/-- One section of the paired reading works for every operation
    respecting agreement and the opposite. These two requirements
    also follow from any rule working on every representative. -/
theorem branch_paired_section (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let recovers := fun (H get : (X → X → Prop) → X → X → Prop) =>
      ∀ U, SameViews Q U → ∀ T, equal (paired U) T → equal (H U) (get T)
    let invariant := fun H : (X → X → Prop) → X → X → Prop =>
      (∀ U V, SameViews Q U → SameViews Q V → equal U V → equal (H U) (H V)) ∧
      ∀ U, SameViews Q U → equal (H U) (H (cross U))
    ∃ lift : (X → X → Prop) → X → X → Prop,
      (∀ T, SameViews Q T → SameViews Q (lift T) ∧ equal (paired (lift T)) T) ∧
      (∀ U, SameViews Q U → ∀ T, equal (paired U) T →
        equal U (lift T) ∨ equal (cross U) (lift T)) ∧
      (∀ H, ((∃ get, recovers H get) ↔ invariant H) ∧
        (invariant H ↔ recovers H (fun T => H (lift T)))) ∧
      recovers (fun U => ReadThrough Q U U) cross ∧
      ¬ ∃ get, recovers (fun U => U) get := by
  intro equal opposite cross paired recovers invariant
  obtain ⟨pick,up,_⟩ := branch_orientation w ee face turn
  let lift := fun T => pick (cross T)
  have flip := branch_crossing w ee back face sq miss
  have read := branch_paired_reading w ee back face sq miss
  have sectionAt (T : X → X → Prop) (t : SameViews Q T) :
      SameViews Q (lift T) ∧ equal (paired (lift T)) T := by
    have rt := up _ (flip T t).1
    have law := read _ rt.1
    have cancel := ((read _ law.1).2.2.2 _ t).1
    exact ⟨rt.1,cancel.mp (fun i j => (law.2.2.1 i j).trans (rt.2 i j))⟩
  have either (U : X → X → Prop) (u : SameViews Q U) (T : X → X → Prop)
      (eq : equal (paired U) T) : equal U (lift T) ∨ equal (cross U) (lift T) := by
    have l := sectionAt T (views_congr (read U u).1 eq)
    exact ((read U u).2.2.2 _ l.1).2.2.mp (fun i j => (eq i j).trans (l.2 i j).symm)
  have must (H get : (X → X → Prop) → X → X → Prop) (ok : recovers H get) :
      invariant H := by
    have same (U V : X → X → Prop) (u : SameViews Q U) (v : SameViews Q V)
        (alternatives : equal U V ∨ equal (cross U) V) : equal (H U) (H V) := by
      have eq := ((read U u).2.2.2 V v).2.2.mpr alternatives
      have a := ok U u _ eq
      have b := ok V v (paired V) (fun _ _ => Iff.rfl)
      exact fun i j => (a i j).trans (b i j).symm
    exact ⟨fun U V u v eq => same U V u v (.inl eq),
      fun U u => same U _ u (flip U u).1 (.inr (fun _ _ => Iff.rfl))⟩
  refine ⟨lift,sectionAt,either,?_,?_,?_⟩
  · intro H
    have via (law : invariant H) : recovers H (fun T => H (lift T)) := by
      intro U u T eq
      have v := (sectionAt T (views_congr (read U u).1 eq)).1
      rcases either U u T eq with first|second
      · exact law.1 U _ u v first
      have other := law.1 _ _ (flip U u).1 v second
      exact fun i j => (law.2 U u i j).trans (other i j)
    refine ⟨⟨?_,fun law => ⟨_,via law⟩⟩,via,must H _⟩
    rintro ⟨get,ok⟩
    exact must H get ok
  · intro U u T eq
    have sqr := (read U u).2.2.1
    have v := branch_cross_congr Q e o f _ _ eq
    exact fun i j => (sqr i j).symm.trans (v i j)
  rintro ⟨get,ok⟩
  exact (flip Q (views_self Q)).2.2.2.1 ((must _ get ok).2 Q (views_self Q))

#print axioms branch_paired_section
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
