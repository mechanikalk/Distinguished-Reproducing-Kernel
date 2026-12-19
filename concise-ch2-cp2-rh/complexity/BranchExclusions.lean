import BranchQueryChoice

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

/-- Every earlier table is the target of a literal unit question.
    More than one question can specify the same target. -/
theorem branch_target_cover (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    ∀ A, SameViews Q A →
      (∃ j, equal (target Q e j) A) ∧
      ∀ j, A e j ↔ equal (target Q e j) A := by
  intro equal move target A a
  have read (j : X) := ((branch_query w ee back face sq miss Q (views_self Q) e j).2.1
    e (fun _ => Iff.rfl)).2 A a
  obtain ⟨j,hit⟩ := (branch_identify w ee a).1
  exact ⟨⟨j,(read j).mp hit⟩,read⟩

/-- Keep the same orientation for every occurrence of a square root. -/
theorem branch_orientation (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∃ lift : (X → X → Prop) → X → X → Prop,
      (∀ A, SameViews Q A → root A (lift A)) ∧
      (∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)) := by
  intro equal root
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  obtain ⟨lift,up,name⟩ := branch_section w ee face turn t e t two
    (rpow_one w (an_sum_axis w am_unit am_unit two))
  refine ⟨lift,?_,name⟩
  intro A a
  obtain ⟨v,z⟩ := (branch_project w e t he two A _).mp (up A a)
  have eq := ((branch_leaf w ee).1 A a _).mp z
  exact ⟨v,fun i j => (eq i j).symm⟩

/-- Express an arbitrary definite test of an earlier table using
    simultaneous absences of literal entries at the next split. Each
    prohibition is definite, and every allowed parent has a witness. -/
theorem branch_exclusions (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let square := fun U => ReadThrough Q U U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ F, binary d R F →
        (∀ j, forbid d R F j ∨ ¬ forbid d R F j) ∧
        binary m R (avoids (forbid d R F)) ∧
        (∀ U, level m R U → (avoids (forbid d R F) U ↔ F (square U))) ∧
        (∀ A, level d R A → (F A ↔ lower (avoids (forbid d R F)) A)) ∧
        (finds m R (avoids (forbid d R F)) ↔ finds d R F) := by
  intro equal move stage level root stable binary finds lower square query target forbid avoids
  intro d m hd dd R r F f
  have self := views_self Q
  have read (j : X) := (branch_query w ee back face sq miss Q self e j).2.2
  have yes (U : X → X → Prop) (u : level m R U) :
      avoids (forbid d R F) U ↔ F (square U) := by
    obtain ⟨v,a⟩ := (branch_project w d m hd dd R U).mp u
    constructor
    · intro clear
      obtain ⟨j,eq⟩ := (branch_target_cover w ee back face sq miss _ (views_product w.1 v v)).1
      have b := branch_change Q e o d R _ _ a (fun i k => (eq i k).symm)
      exact (f.2 _ a).resolve_right (fun no =>
        clear j ⟨b,fun hit => no ((f.1 _ _ eq).mp hit)⟩ ((read j U v).mpr eq))
    rintro p j ⟨_,no⟩ hit
    exact no ((f.1 _ _ ((read j U v).mp hit)).mpr p)
  have keep : stable (avoids (forbid d R F)) := by
    intro U V uv
    have cmp (j : X) := (branch_return_entry w ee m R Q self j).1 U V uv
    exact ⟨fun clear j bad hit => clear j bad ((cmp j).mpr hit),
      fun clear j bad hit => clear j bad ((cmp j).mp hit)⟩
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have pass (A : X → X → Prop) (a : level d R A) :
      F A ↔ lower (avoids (forbid d R F)) A := by
    constructor
    · intro p
      have z := up A (branch_last Q e o d R A a)
      have v := (branch_root_level w d m hd dd R _ _ z).mpr a
      exact ⟨_,z,(yes _ v).mpr ((f.1 _ _ z.2).mpr p)⟩
    rintro ⟨U,z,p⟩
    have u := (branch_root_level w d m hd dd R U A z).mpr a
    exact (f.1 _ _ z.2).mp ((yes U u).mp p)
  refine ⟨?_,⟨keep,?_⟩,yes,pass,?_⟩
  · intro j
    rcases (branch_query_test w ee back face sq miss d hd R Q r self e j).1 with a|no
    · rcases f.2 _ a with p|fail
      · exact .inr (fun h => h.2 p)
      exact .inl ⟨a,fail⟩
    exact .inr (fun h => no h.1)
  · intro U u
    rcases f.2 _ ((branch_project w d m hd dd R U).mp u).2 with p|no
    · exact .inl ((yes U u).mpr p)
    exact .inr (fun h => no ((yes U u).mp h))
  constructor
  · rintro ⟨U,u,p⟩
    exact ⟨_,((branch_project w d m hd dd R U).mp u).2,(yes U u).mp p⟩
  rintro ⟨A,a,p⟩
  obtain ⟨V,z,h⟩ := (pass A a).mp p
  exact ⟨_,(branch_root_level w d m hd dd R V A z).mpr a,h⟩

#print axioms branch_target_cover
#print axioms branch_orientation
#print axioms branch_exclusions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
