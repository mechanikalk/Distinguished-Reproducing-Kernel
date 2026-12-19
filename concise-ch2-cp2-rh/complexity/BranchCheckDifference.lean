import BranchCheckPath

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

/-- Turn a failure of agreement into an actual disputed terminal.
    Test each directed difference at the parent supplied by the
    common choice rule, then lift a successful parent. -/
theorem branch_check_difference (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let conflict := fun d m R (F G : (X → X → Prop) → Prop) =>
      ∃ U, level m R U ∧
        ((avoids (forbid d R F) U ∧ ¬ avoids (forbid d R G) U) ∨
         (avoids (forbid d R G) U ∧ ¬ avoids (forbid d R F) U))
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ F G, binary d R F → binary d R G →
        (¬ sameOn d R F G ↔ conflict d m R F G) := by
  intro equal move stage level stable binary sameOn query target forbid avoids conflict
  intro t n d m two power dd R r F G f g
  have hd := (branch_power_cancel w two power).1
  have rule := branch_exclusions w ee back face sq miss turn d m hd dd R r
  constructor
  · intro apart
    obtain ⟨pick,select⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
    obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
    have compare (H J : (X → X → Prop) → Prop) (h : binary d R H) (j : binary d R J) :
        (∃ U, level m R U ∧ avoids (forbid d R H) U ∧ ¬ avoids (forbid d R J) U) ∨
        (∀ A, level d R A → H A → J A) := by
      let D := fun A => H A ∧ ¬ J A
      have dec : binary d R D := branch_test_difference Q e o d R H J h j
      have sel := select R D r dec
      rcases dec.2 _ sel.1 with hit|none
      · have rt := up _ (branch_last Q e o _ _ _ sel.1)
        have u := (branch_root_level w d m hd dd R _ _ rt).mpr sel.1
        have rh := ((rule H h).2.2.1 _ u).trans (h.1 _ _ rt.2)
        have rj := ((rule J j).2.2.1 _ u).trans (j.1 _ _ rt.2)
        exact .inl ⟨_,u,rh.mpr hit.1,fun q => hit.2 (rj.mp q)⟩
      exact .inr (fun A a p => (j.2 A a).resolve_right (fun no =>
        none (sel.2.1.mpr ⟨A,a,p,no⟩)))
    rcases compare F G f g with ⟨U,u,yes⟩|fg
    · exact ⟨U,u,.inl yes⟩
    rcases compare G F g f with ⟨U,u,yes⟩|gf
    · exact ⟨U,u,.inr yes⟩
    exact (apart (fun A a => ⟨fg A a,gf A a⟩)).elim
  rintro ⟨U,u,disagree⟩ same
  have a := ((branch_project w d m hd dd R U).mp u).2
  have eq := ((rule F f).2.2.1 U u).trans ((same _ a).trans ((rule G g).2.2.1 U u).symm)
  rcases disagree with left|right
  · exact left.2 (eq.mp left.1)
  exact right.2 (eq.mpr right.1)

#print axioms branch_check_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
