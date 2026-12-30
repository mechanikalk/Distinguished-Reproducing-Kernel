import BUlReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Search an initial segment. Once the last row fails, every possible
    witness lies in the preceding segment. -/
theorem bce_search (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r)
    (test : ∀ a, rc_count Q e o a → Within Q e o a r → C a ∨ ¬ C a)
    (stable : ∀ a b, SameRow Q a b → C a → C b) :
    (∃ a, rc_count Q e o a ∧ Within Q e o a r ∧ C a) ∨
    ¬ (∃ a, rc_count Q e o a ∧ Within Q e o a r ∧ C a) := by
  let seen := fun i => ∃ a, rc_count Q e o a ∧ Within Q e o a i ∧ C a
  refine rc_induct hr (fun i => Within Q e o i r → seen i ∨ ¬ seen i) ?_ ?_ (bo_inside w)
  · intro i io ir
    rcases test i (rc_null io) ir with yes|no
    · exact .inl ⟨i,rc_null io,bo_inside w,yes⟩
    refine .inr ?_
    rintro ⟨a,ha,ai,ca⟩
    have ia : Within Q e o i a := ⟨a,ha,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
    exact no (stable a i (count_bound_antisymm w ai ia) ca)
  intro i j hi prev ij jr
  rcases test j (rc_succ hi ij) jr with yes|no
  · exact .inl ⟨j,rc_succ hi ij,bo_inside w,yes⟩
  have step : Within Q e o i j := ⟨e,count_one w,ij⟩
  rcases prev (within_trans w step jr) with ⟨a,ha,ai,ca⟩|miss
  · exact .inl ⟨a,ha,within_trans w ai step,ca⟩
  refine .inr ?_
  rintro ⟨a,ha,aj,ca⟩
  exact miss ⟨a,ha,bqh_back w ij aj (fun eq => no (stable a j eq ca)),ca⟩

/-- Search a signed box by testing both signs of each magnitude. -/
theorem bce_signed (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r)
    (test : ∀ a, Box Q e o a r → C a ∨ ¬ C a)
    (stable : ∀ a b, SameRow Q a b → C a → C b) :
    (∃ a, Box Q e o a r ∧ C a) ∨ ¬ (∃ a, Box Q e o a r ∧ C a) := by
  let hit := fun a => ∃ x, (SameRow Q x a ∨ IntrinsicSum Q a x o) ∧ C x
  have check : ∀ a, rc_count Q e o a → Within Q e o a r → hit a ∨ ¬ hit a := by
    intro a ha ar
    rcases test a ⟨a,ha,ar,.inl am_refl⟩ with yes|no
    · exact .inl ⟨a,.inl am_refl,yes⟩
    obtain ⟨z,az⟩ := (an_group w).reversible.onto a o
    rcases test z ⟨a,ha,ar,.inr az⟩ with yes|nz
    · exact .inl ⟨z,.inr az,yes⟩
    refine .inr ?_
    rintro ⟨x,sign,cx⟩
    rcases sign with xa|ax
    · exact no (stable x a xa cx)
    exact nz (stable x z (an_unique w ax az) cx)
  have move : ∀ a b, SameRow Q a b → hit a → hit b := by
    rintro a b ab ⟨x,sign,cx⟩
    rcases sign with xa|ax
    · exact ⟨x,.inl (am_trans xa ab),cx⟩
    exact ⟨x,.inr ((ag_rows w ab am_refl am_refl).mp ax),cx⟩
  rcases bce_search w hr check move with ⟨a,ha,ar,x,sign,cx⟩|miss
  · exact .inl ⟨x,⟨a,ha,ar,sign⟩,cx⟩
  refine .inr ?_
  rintro ⟨x,⟨a,ha,ar,sign⟩,cx⟩
  exact miss ⟨a,ha,ar,x,sign,cx⟩

#print axioms bce_search
#print axioms bce_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
