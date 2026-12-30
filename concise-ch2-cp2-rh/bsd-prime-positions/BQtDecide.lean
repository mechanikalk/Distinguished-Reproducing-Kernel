import BQtSplit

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

/-- The old remaining hits occupied by the enlarged cube. -/
def BQtSide (Q : X → X → Prop) (e o A B p : X) (R S : X → X → Prop) (t : X) : Prop :=
  BVLeft Q e o A B p R t ∧ BVMarked Q e o p S t

theorem bqt_decide (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (list : BCuList Q e o A B i S) :
    BVOutside Q e o (fun p => ∀ t, BVMarked Q e o p S t ∨ ¬ BVMarked Q e o p S t) := by
  refine list (fun _ F => BVOutside Q e o (fun p =>
    ∀ t, BVMarked Q e o p F t ∨ ¬ BVMarked Q e o p F t)) ?_ ?_
  · intro _ _
    refine bv_all w ?_
    intro _ _ _
    exact .inr (fun ⟨_,_,no,_⟩ => no.elim)
  intro _ _ F x y old _ pt _
  refine bv_map (bv_join w old (bv_seen w hA hB pt)) ?_
  rintro p hp ⟨prev,seen⟩ t
  rcases prev t with yes|no
  · exact .inl ((blf_mark w).mpr (.inl yes))
  obtain ⟨m,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨u,cell,_⟩ := seen m pp
  rcases hs_row_cases w u t with ut|miss
  · exact .inl ((blf_mark w).mpr (.inr (bv_cell_move w cell am_refl am_refl ut)))
  exact .inr (fun hit => miss (bv_cell_same w hp pp cell (((blf_mark w).mp hit).resolve_left no)))

#print axioms BQtSide
#print axioms bqt_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
