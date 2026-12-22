import OPTailRows

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Each row counted on the left consumes a distinct row of
    the right product. Compare the sizes in any removal order. -/
theorem op_tail_subset {S T : X → Prop} (w : rw_marked Q e o f M D P)
    (left : OPRowProduct Q e o S i x) (right : OPRowProduct Q e o T j y)
    (keep : ∀ p, S p → T p) : Within Q e o i j := by
  refine op_row_induct left (fun U a _ => ∀ V b z, OPRowProduct Q e o V b z →
    (∀ p, U p → V p) → Within Q e o a b) ?_ ?_ T j y right keep
  · intro _ _ _ _ ao _ _ b _ rows _
    exact ⟨b,(op_row_counts w rows).1,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  intro U R p a c _ _ up hp drop _ ih ac _ V b z rows all
  obtain ⟨W,d,g,cut,rest,db,_⟩ := op_row_strip w rows (all p up) hp
  exact (op_shift w (an_swap w ac) (an_swap w db)).mpr (ih W d g rest
    (fun q rq => (cut q).mpr ⟨all q ((drop q).mp rq).1,((drop q).mp rq).2⟩))

/-- Either every family fits the proposed size or one can
    exhibit a family with exactly one more prime row. -/
theorem op_tail_cases (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (hk : rc_count Q e o k)
    (ke : IntrinsicSum Q k e l) :
    OPFew Q e o n k ∨ ∃ S y, OPRowProduct Q e o S l y ∧
      ∀ p, S p → CountPrime Q e o p ∧ CountDvd Q e o p n := by
  obtain ⟨j,z,rows⟩ := op_tail_rows w read
  rcases op_bound w (op_row_counts w rows).1 hk with jk|kj
  · exact .inl ⟨hk,fun _ _ _ prod all => within_trans w (op_tail_subset w prod rows all) jk⟩
  exact .inr (op_crowd_trim w (rc_succ hk ke) rows (op_many_succ w kj ke))

#print axioms op_tail_subset
#print axioms op_tail_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
