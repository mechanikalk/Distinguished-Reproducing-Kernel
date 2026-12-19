import BranchFaithful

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

/-- When one comparison descends, a decomposition at the preceding
    depth lifts by extending exactly the part invisible to the test. -/
theorem branch_raise_cut (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let cut := fun t n d R (F : (X → X → Prop) → Prop) j k q h (G : (X → X → Prop) → Prop) =>
      IntrinsicSum Q j k n ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t k h ∧ binary q R G ∧
      (∀ U, level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
      (∀ A, level q R A → ∀ U, level h A U → (F U ↔ G A)) ∧
      (∀ A B, level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
      ∀ A B U V, level q R A → level q R B → level h A U → level h B V →
        (same d F U V ↔ equal A B)
    ∀ t n l d m, IntrinsicSum Q e e t → IntrinsicSum Q n e l →
      rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R F H, (∀ U, level m R U → (F U ↔ H (ReadThrough Q U U))) →
        (∀ U V, level m R U → level m R V →
          (same m F U V ↔ same d H (ReadThrough Q U U) (ReadThrough Q V V))) →
        ∀ j k q h G, cut t n d R H j k q h G →
          ∃ s p, cut t l m R F j s q p G := by
  intro equal move stage level stable binary same cut t n l d m two nl hd dd R F H read desc j k q h G
  rintro ⟨jk,jq,kh,g,cover,pass,sep,cmp⟩
  obtain ⟨s,ks⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨p,tp,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) h
  have hh := ad_right w (an_group w) two am_one_left am_one_left tp
  have project := branch_project w d m hd dd
  have tail' := branch_project w h p (branch_power_cancel w two kh).1 hh
  have lift (A U : X → X → Prop) (a : level q R A) (u : level p A U) : level m R U := by
    obtain ⟨r,z⟩ := (tail' A U).mp u
    exact (project R U).mpr ⟨r,(cover _).mpr ⟨A,a,z⟩⟩
  refine ⟨s,p,(rc_add_step w ks jk).mpr nl,jq,rpow_succ kh ks tp,g,?_,?_,sep,?_⟩
  · intro U
    constructor
    · intro u
      obtain ⟨r,z⟩ := (project R U).mp u
      obtain ⟨A,a,b⟩ := (cover _).mp z
      exact ⟨A,a,(tail' A U).mpr ⟨r,b⟩⟩
    rintro ⟨A,a,b⟩
    exact lift A U a b
  · intro A a U u
    exact (read U (lift A U a u)).trans (pass A a _ ((tail' A U).mp u).2)
  intro A B U V a b u v
  exact (desc U V (lift A U a u) (lift B V b v)).trans
    (cmp A B _ _ a b ((tail' A U).mp u).2 ((tail' B V).mp v).2)

#print axioms branch_raise_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
