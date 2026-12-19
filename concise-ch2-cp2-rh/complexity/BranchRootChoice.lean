import BranchExclusions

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

/-- Reading the left table on a hit and the right table on a miss
    respects table agreement and equivalence of the answer. -/
theorem branch_gate (X : Type) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    ∀ (p q : Prop) (U V A B : X → X → Prop),
      (p → equal (choose p U V) U) ∧
      (¬ p → equal (choose p U V) V) ∧
      ((p ↔ q) → equal U A → equal V B → equal (choose p U V) (choose q A B)) := by
  intro equal choose p q U V A B
  refine ⟨?_,?_,?_⟩
  · intro yes i j
    exact ⟨fun h => (h.resolve_right (fun t => t.1 yes)).2,fun h => .inl ⟨yes,h⟩⟩
  · intro no i j
    exact ⟨fun h => (h.resolve_left (fun t => no t.1)).2,fun h => .inr ⟨no,h⟩⟩
  intro eq ua vb i j
  constructor
  · rintro (⟨a,u⟩|⟨b,v⟩)
    · exact .inl ⟨eq.mp a,(ua i j).mp u⟩
    exact .inr ⟨fun a => b (eq.mpr a),(vb i j).mp v⟩
  rintro (⟨a,u⟩|⟨b,v⟩)
  · exact .inl ⟨eq.mpr a,(ua i j).mpr u⟩
  exact .inr ⟨fun a => b (eq.mp a),(vb i j).mpr v⟩

/-- At any one split, inspect the same oriented child first. Its
    opposite exhausts the other possibility. The selected root is
    defined even if both children fail. -/
theorem branch_root_choice (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    ∃ next : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop,
      ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
        ∀ R F, binary m R F →
          binary d R (lower F) ∧ (finds d R (lower F) ↔ finds m R F) ∧
          ∀ A, level d R A →
            root A (next A F) ∧ (F (next A F) ↔ lower F A) ∧
            ∀ B G, equal A B → sameOn m R F G → equal (next A F) (next B G) := by
  intro equal move stage level root stable binary finds lower sameOn
  let opposite := fun x y => ∃ a b c g,
    ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
    ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
    IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
  let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
  let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
  obtain ⟨lift,up,name⟩ := branch_orientation w ee face turn
  let next := fun A (F : (X → X → Prop) → Prop) =>
    choose (F (lift A)) (lift A) (cross (lift A))
  refine ⟨next,?_⟩
  intro d m hd dd R F ok
  have here (A : X → X → Prop) (a : level d R A) := up A (branch_last Q e o d R A a)
  have child (A : X → X → Prop) (a : level d R A) :
      root A (next A F) ∧ (F (next A F) ↔ lower F A) := by
    have z := here A a
    have v := (branch_root_level w d m hd dd R _ _ z).mpr a
    have gate := branch_gate X (F (lift A)) (F (lift A)) (lift A) (cross (lift A)) Q Q
    have change (U : X → X → Prop) (u : root A U) (eq : equal (next A F) U)
        (yes : lower F A → F U) : root A (next A F) ∧ (F (next A F) ↔ lower F A) := by
      have rt : root A (next A F) := ⟨views_congr u.1 (fun i j => (eq i j).symm),
        fun i j => (branch_product_congr (Q:=Q) eq eq i j).trans (u.2 i j)⟩
      exact ⟨rt,fun p => ⟨_,rt,p⟩,fun p => (ok.1 _ _ eq).mpr (yes p)⟩
    rcases ok.2 _ v with hit|no
    · exact change _ z (gate.1 hit) (fun _ => hit)
    have other := (branch_crossing w ee back face sq miss _ z.1).2.2.2.2
    have alt : root A (cross (lift A)) := ⟨other.1,fun i j => (other.2 i j).trans (z.2 i j)⟩
    apply change _ alt (gate.2.1 no)
    rintro ⟨U,u,p⟩
    obtain ⟨_,same,split⟩ := (branch_paired_reading w ee back face sq miss _ z.1).2.2.2 U u.1
    have pair := same.mpr (fun i j => (z.2 i j).trans (u.2 i j).symm)
    have flip := (split.mp pair).resolve_left (fun eq => no ((ok.1 _ _ eq).mpr p))
    exact (ok.1 _ _ flip).mpr p
  refine ⟨⟨branch_lower_stable Q F,?_⟩,?_,?_⟩
  · intro A a
    obtain ⟨z,test⟩ := child A a
    rcases ok.2 _ ((branch_root_level w d m hd dd R _ _ z).mpr a) with hit|no
    · exact .inl (test.mp hit)
    exact .inr (fun p => no (test.mpr p))
  · constructor
    · rintro ⟨A,a,U,z,p⟩
      exact ⟨U,(branch_root_level w d m hd dd R U A z).mpr a,p⟩
    rintro ⟨U,u,p⟩
    obtain ⟨v,a⟩ := (branch_project w d m hd dd R U).mp u
    exact ⟨_,a,U,⟨v,fun _ _ => Iff.rfl⟩,p⟩
  intro A a
  refine ⟨(child A a).1,(child A a).2,?_⟩
  intro B G ab cmp
  have ha := branch_last Q e o d R A a
  have z := here A a
  have eq := (name A B ha (views_congr ha ab)).mpr ab
  have lv := (branch_root_level w d m hd dd R _ _ z).mpr a
  have lb := branch_change Q e o m R _ _ lv eq
  have gate := branch_gate X (F (lift A)) (G (lift B)) (lift A) (cross (lift A))
    (lift B) (cross (lift B))
  exact gate.2.2 ((ok.1 _ _ eq).trans (cmp _ lb)) eq (branch_cross_congr Q e o f _ _ eq)

#print axioms branch_gate
#print axioms branch_root_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
