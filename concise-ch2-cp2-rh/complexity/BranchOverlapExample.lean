import BranchFiberPair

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

/-- Each restriction excludes one table up to agreement. Above the
    doubled unit any two restrictions have a common hit, yet the whole
    family has none. Omitting one restriction leaves exactly its own
    table, up to agreement, as the common hit of the others. -/
theorem branch_overlap_example (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let excluding := fun A U => ¬ equal A U
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ro_less Q e o t d →
      ∀ R, SameViews Q R →
        (∃ A, level d R A) ∧
        (∀ A, level d R A → binary d R (excluding A) ∧ finds d R (excluding A)) ∧
        (∀ A B, level d R A → level d R B →
          (sameOn d R (excluding A) (excluding B) ↔ equal A B)) ∧
        (∀ A B, level d R A → level d R B →
          ∃ U, level d R U ∧ excluding A U ∧ excluding B U) ∧
        (∀ A U, level d R A → level d R U →
          ((∀ B, level d R B → ¬ equal A B → excluding B U) ↔ equal A U)) ∧
        ¬ (∃ U, level d R U ∧ ∀ A, level d R A → excluding A U) := by
  intro equal move stage level stable binary sameOn finds excluding t n d two power td R r
  have unit := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have ho : rc_count Q e o o := rc_null am_refl
  have he := rc_succ ho unit
  have oe := roc_next w unit
  have et := roc_next w two
  have pair : ∀ A B, level d R A → level d R B →
      ∃ U, level d R U ∧ excluding A U ∧ excluding B U := by
    intro A B a b
    obtain ⟨p,hp,step,I,full,onto,faith⟩ := branch_omit w ee t n d two power R A a
    have ep : ro_less Q e o e p := by
      rcases branch_cut_successor w hp step (rc_succ he two) td with lt|same
      · exact ro_trans w et lt
      exact ro_lt_rows w et am_refl same
    obtain ⟨U,iu⟩ := full o ho (ro_trans w oe ep)
    obtain ⟨V,iv⟩ := full e he ep
    obtain ⟨u,au⟩ := (onto U).mpr ⟨o,iu⟩
    obtain ⟨v,av⟩ := (onto V).mpr ⟨e,iv⟩
    rcases (branch_table_test w ee d R B b).2 U u with bu|apart
    · refine ⟨V,v,av,?_⟩
      intro bv
      exact ro_strict w oe (((faith o U iu).2.2 e V iv).mpr
        (fun i j => (bu i j).symm.trans (bv i j)))
    exact ⟨U,u,au,apart⟩
  refine ⟨?_,?_,?_,pair,?_,?_⟩
  · obtain ⟨I,full,onto,_⟩ := branch_index_level w ee t n d two power R r
    obtain ⟨A,a⟩ := full o ho (ro_trans w oe (ro_trans w et td))
    exact ⟨A,(onto A).mpr ⟨o,a⟩⟩
  · intro A a
    obtain ⟨U,u,au,_⟩ := pair A A a a
    exact ⟨branch_negate Q e o d R _ (branch_table_test w ee d R A a),U,u,au⟩
  · intro A B a b
    constructor
    · intro same
      rcases (branch_table_test w ee d R A a).2 B b with eq|no
      · exact eq
      exact ((same B b).mp no (fun _ _ => Iff.rfl)).elim
    intro eq U _
    exact ⟨fun no h => no (fun i j => (eq i j).trans (h i j)),
      fun no h => no (fun i j => (eq i j).symm.trans (h i j))⟩
  · intro A U a u
    constructor
    · intro hit
      rcases (branch_table_test w ee d R A a).2 U u with eq|no
      · exact eq
      exact (hit U u no (fun _ _ => Iff.rfl)).elim
    exact fun au B _ no bu => no (fun i j => (au i j).trans (bu i j).symm)
  rintro ⟨U,u,hit⟩
  exact hit U u (fun _ _ => Iff.rfl)

#print axioms branch_overlap_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
