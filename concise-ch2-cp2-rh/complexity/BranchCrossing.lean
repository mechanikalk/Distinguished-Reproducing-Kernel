import BranchTwoCoordinates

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

/-- Transport the first argument of every entry across the same
    coordinate match. Agreement of source tables suffices. -/
theorem branch_cross_congr (Q : X → X → Prop) (e o f : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    ∀ U V, equal U V → equal (cross U) (cross V) := by
  intro equal opposite cross U V eq i j
  constructor
  · rintro ⟨x,z,u⟩
    exact ⟨x,z,(eq x j).mp u⟩
  rintro ⟨x,z,v⟩
  exact ⟨x,z,(eq x j).mpr v⟩

/-- The coordinate change is the compact exchange on every table.
    It takes a terminal to the other root and returns it on repetition. -/
theorem branch_crossing (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∀ U, SameViews Q U →
      SameViews Q (cross U) ∧
      equal (cross U) (ReadThrough Q U (Links K)) ∧
      equal (cross (cross U)) U ∧
      ¬ equal U (cross U) ∧ root (ReadThrough Q U U) (cross U) := by
  intro equal opposite cross root U u
  obtain ⟨total,rows⟩ := branch_two_coordinates w back face
  have k := branch_compact w face
  have via (A : X → X → Prop) (a : SameViews Q A) :
      equal (cross A) (ReadThrough Q A (Links K)) := by
    intro i j
    refine Iff.trans ?_ (branch_commute w ee k a i j)
    have match' (x : X) (z : opposite i x) :
        ReadThrough Q (Links K) A i j ↔ A x j :=
      views_through a ((face i x).mp ((rows i x).1.mp z))
    constructor
    · rintro ⟨x,z,p⟩
      exact (match' x z).mpr p
    intro p
    obtain ⟨x,z,_⟩ := total i
    exact ⟨x,z,(match' x z).mp p⟩
  have same := via U u
  have product := views_product w.1 u k
  have v := views_congr product (S:=cross U) (fun i j => (same i j).symm)
  have second := via _ v
  have move := branch_product_congr (Q:=Q) same (show equal (Links K) (Links K) from fun _ _ => Iff.rfl)
  have assoc := views_associate u k k w.1
  have end' := branch_product_congr (Q:=Q) (show equal U U from fun _ _ => Iff.rfl) sq
  have ex := branch_exchange w ee face sq miss U u
  have squares := branch_product_congr (Q:=Q) same same
  refine ⟨v,same,?_,?_,v,fun i j => (squares i j).trans (ex.1.2 i j)⟩
  · exact fun i j => (second i j).trans ((move i j).trans
      ((assoc i j).trans ((end' i j).trans (views_right_unit u i j))))
  exact fun z => ex.2 (fun i j => (z i j).trans (same i j))

#print axioms branch_cross_congr
#print axioms branch_crossing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
