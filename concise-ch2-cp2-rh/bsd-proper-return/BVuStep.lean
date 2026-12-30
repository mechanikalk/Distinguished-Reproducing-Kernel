import BVuCross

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

/-- Induction on a calculation with the existing divisor pass.
    Start at a thin row. To go back through a pass, add just a row
    whose full tail is already controlled. -/
def BVuBack (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ C : (X → X → Prop) → Prop,
    (∀ F, BOData Q e o F → BOThin Q e o F → C F) →
    (∀ F H R, BOData Q e o F → BOData Q e o H → BOData Q e o R →
      BGeAdd Q e o F H R → BOThin Q e o H → C (BODiv Q e o F) → C R) → C G

theorem bvu_start (data : BOData Q e o G) (thin : BOThin Q e o G) : BVuBack Q e o G :=
  fun _ base _ => base _ data thin

theorem bvu_step (src : BOData Q e o F) (out : BOData Q e o H)
    (data : BOData Q e o G) (add : BGeAdd Q e o F H G)
    (thin : BOThin Q e o H) (old : BVuBack Q e o (BODiv Q e o F)) : BVuBack Q e o G :=
  fun C base step => step _ _ _ src out data add thin (old C base step)

/-- Every such calculation gives both estimates on the very same row.
    The second conclusion gives returns at late endpoints. -/
theorem bvu_read (w : rw_marked Q e o f M D P) (old : BVuBack Q e o G) :
    BCrSmall Q e o G ∧ BExRecur Q e o G := by
  refine old (fun R => BCrSmall Q e o R ∧ BExRecur Q e o R)
    (fun _ data thin => ⟨bcr_start w data thin,bex_recur w data thin⟩) ?_
  intro F H R src out data add thin ih
  have small := bcr_down w src ih.1
  exact ⟨bvu_small w src data out add small (bcr_start w out thin),
    bvu_cross w src data out add small (bex_back w src ih.2) thin⟩

/-- The difference of a row from itself has vanishing double sums,
    also when the row is already the output of a divisor pass. -/
theorem bvu_zero (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (data : BOData Q e o G) (sub : BGeAdd Q e o G F F) :
    BOThin Q e o G := by
  intro m hm _
  refine ⟨o,rc_null am_refl,?_⟩
  intro n x y s hn nn _ nx mx sq
  obtain ⟨a,na⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have xo := (an_group w).cancel (an_swap w (bpg_total_add w data src src sub n x a a hn nx na na))
    (zero a).2 am_refl
  exact ⟨o,rc_null am_refl,⟨s,count_mul w hn hn sq,(zero s).1⟩,
    .inl ((am_zero w mx).mpr (.inr xo))⟩

#print axioms BVuBack
#print axioms bvu_start
#print axioms bvu_step
#print axioms bvu_read
#print axioms bvu_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
