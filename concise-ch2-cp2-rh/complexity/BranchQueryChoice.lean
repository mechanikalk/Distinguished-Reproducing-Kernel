import BranchQuery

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

/-- One lift works for every comparison table, question, parent
    and depth. The output reconstructed from any successful entry
    preserves all other literal answers on that same witness. -/
theorem branch_query_choice (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    ∃ lift : (X → X → Prop) → X → X → Prop,
      (∀ A, SameViews Q A → root A (lift A)) ∧
      (∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)) ∧
      ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
        ∀ R S, SameViews Q R → SameViews Q S → ∀ i j,
          (finds m R (query S i j) ↔ level d R (target S i j)) ∧
          ((level m R (lift (target S i j)) ∧ query S i j (lift (target S i j))) ∨
            ∀ V, level m R V → ¬ query S i j V) ∧
          ∀ V, level m R V → query S i j V →
            level m R (lift (target S i j)) ∧
            ∀ T, SameViews Q T → ∀ u v, (query T u v V ↔ equal (target S i j) (target T u v)) ∧
              (query T u v V ↔ query T u v (lift (target S i j))) := by
  intro equal move stage level root finds query target
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  obtain ⟨lift,up,name⟩ := branch_section w ee face turn t e t two
    (rpow_one w (an_sum_axis w am_unit am_unit two))
  have step (A : X → X → Prop) (a : SameViews Q A) : root A (lift A) := by
    obtain ⟨v,z⟩ := (branch_project w e t he two A _).mp (up A a)
    have eq := ((branch_leaf w ee).1 A a _).mp z
    exact ⟨v,fun i j => (eq i j).symm⟩
  refine ⟨lift,step,name,?_⟩
  intro d m hd dd R S r s i j
  let Z := target S i j
  have read := (branch_query w ee back face sq miss S s i j).2.2
  have need (V : X → X → Prop) (v : level m R V) (p : query S i j V) : level d R Z := by
    obtain ⟨hv,z⟩ := (branch_project w d m hd dd R V).mp v
    have eq := (read V hv).mp p
    exact branch_change Q e o d R _ _ z (fun u l => (eq u l).symm)
  have give (z : level d R Z) : level m R (lift Z) ∧ query S i j (lift Z) := by
    obtain ⟨h,l⟩ := step Z (branch_last Q e o d R Z z)
    exact ⟨(branch_root_level w d m hd dd R _ Z ⟨h,l⟩).mpr z,
      (read _ h).mpr (fun i j => (l i j).symm)⟩
  refine ⟨⟨?_,fun z => ⟨_,give z⟩⟩,?_,?_⟩
  · rintro ⟨V,v,p⟩
    exact need V v p
  · rcases (branch_query_test w ee back face sq miss d hd R S r s i j).1 with yes|no
    · exact .inl (give yes)
    exact .inr (fun V v p => no (need V v p))
  intro V v p
  have z := need V v p
  have hv := branch_last Q e o m R V v
  have eq := (read V hv).mp p
  have l := step Z (branch_last Q e o d R Z z)
  refine ⟨(give z).1,?_⟩
  intro T s' u k
  have test := (branch_query w ee back face sq miss T s' u k).2.2
  have both (A : X → X → Prop) (a : SameViews Q A) (az : equal (ReadThrough Q A A) Z) :
      query T u k A ↔ equal Z (target T u k) :=
    (test A a).trans ⟨fun h x y => (az x y).symm.trans (h x y).symm,
      fun h x y => (h x y).symm.trans (az x y).symm⟩
  have now := both V hv (fun x y => (eq x y).symm)
  exact ⟨now,now.trans (both _ l.1 l.2).symm⟩

#print axioms branch_query_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
