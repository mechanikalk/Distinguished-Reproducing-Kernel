import BranchFactorTest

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

/-- Crossing both arguments gives exactly the direct reading. In
    particular the return through a root can be obtained before
    either root is chosen, using just its parent and the test table. -/
theorem branch_cross_product (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    ∀ A S, SameViews Q A → SameViews Q S →
      equal (ReadThrough Q (cross S) (cross A)) (ReadThrough Q S A) ∧
      ∀ U, root A U → equal (paired U) (cross A) ∧
        equal (ReadThrough Q U (ReadThrough Q S U)) (ReadThrough Q (cross S) (cross A)) := by
  intro equal root opposite cross paired A S a s
  have via := branch_crossing w ee back face sq miss
  have k := branch_compact w face
  have cp : equal (ReadThrough Q (cross S) (cross A)) (ReadThrough Q S A) := by
    have z := branch_product_congr (Q:=Q) (via S s).2.1
      (show equal (cross A) (cross A) from fun _ _ => Iff.rfl)
    have c := (via A a).1
    have inner := branch_commute w ee k c
    have back' := (via (cross A) c).2.1
    have twice := (via A a).2.2.1
    have out : equal (ReadThrough Q (Links K) (cross A)) A :=
      fun i j => (inner i j).trans ((back' i j).symm.trans (twice i j))
    have value := branch_product_congr (Q:=Q) (show equal S S from fun _ _ => Iff.rfl) out
    exact fun i j => (z i j).trans ((views_associate s k c w.1 i j).trans (value i j))
  refine ⟨cp,?_⟩
  intro U u
  have z := (branch_paired_reading w ee back face sq miss U u.1).2.1
  have lift := branch_cross_congr Q e o f _ _ u.2
  have move := branch_commute w ee u.1 (views_product w.1 s u.1)
  have step := views_associate s u.1 u.1 w.1
  have end' := branch_product_congr (Q:=Q) (show equal S S from fun _ _ => Iff.rfl) u.2
  exact ⟨fun i j => (z i j).trans (lift i j),fun i j =>
    (move i j).trans ((step i j).trans ((end' i j).trans (cp i j).symm))⟩

/-- An actual question from the return datum admits the shorter
    description. Search and arbitrary lift work for the same cell
    and the same comparison table on both sides. -/
theorem branch_direct_return (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let factors := fun d R (F : (X → X → Prop) → Prop) =>
      ∃ G, stable G ∧ ∀ U, level d R U → (F U ↔ G (paired U))
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R S, SameViews Q S → ∀ i j,
        factors m R (fun U => ReadThrough Q U (ReadThrough Q S U) i j) ∧
        (finds m R (fun U => ReadThrough Q U (ReadThrough Q S U) i j) ↔
         finds d R (fun A => ReadThrough Q (cross S) (cross A) i j)) ∧
        ∀ A, level d R A → (∃ U, root A U) ∧ ∀ U, root A U →
          level m R U ∧ (ReadThrough Q U (ReadThrough Q S U) i j ↔
            ReadThrough Q (cross S) (cross A) i j) := by
  intro equal move stage level root stable opposite cross paired factors finds d m hd dd R S s i j
  have read := branch_cross_product w ee back face sq miss
  have lift := branch_level_lift w ee supply d m hd dd R
  have step (A U : X → X → Prop) (a : level d R A) (rt : root A U) :=
    (read A S (branch_last Q e o d R A a) s).2 U rt
  refine ⟨?_,?_,?_⟩
  · refine ⟨fun B => ReadThrough Q (cross S) B i j,?_,?_⟩
    · exact fun B C eq => branch_product_congr (Q:=Q)
        (show equal (cross S) (cross S) from fun _ _ => Iff.rfl) eq i j
    intro U u
    obtain ⟨v,z⟩ := (branch_project w d m hd dd R U).mp u
    obtain ⟨p,h⟩ := step _ U z ⟨v,fun _ _ => Iff.rfl⟩
    exact (h i j).trans (branch_product_congr (Q:=Q)
      (show equal (cross S) (cross S) from fun _ _ => Iff.rfl) p i j).symm
  · constructor
    · rintro ⟨U,u,hit⟩
      obtain ⟨v,z⟩ := (branch_project w d m hd dd R U).mp u
      exact ⟨_,z,((step _ U z ⟨v,fun _ _ => Iff.rfl⟩).2 i j).mp hit⟩
    rintro ⟨A,a,hit⟩
    obtain ⟨U,u,rt⟩ := lift A a
    exact ⟨U,u,((step A U a rt).2 i j).mpr hit⟩
  intro A a
  obtain ⟨U,_,rt⟩ := lift A a
  exact ⟨⟨U,rt⟩,fun V v => ⟨(branch_root_level w d m hd dd R V A v).mpr a,(step A V a v).2 i j⟩⟩

#print axioms branch_cross_product
#print axioms branch_direct_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
