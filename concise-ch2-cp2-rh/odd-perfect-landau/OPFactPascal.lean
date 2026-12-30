import OPFact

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

/-- The product is independent of names and order of the factors. -/
theorem op_fact_unique (w : rw_marked Q e o f M D P)
    (left : OPFact Q e o i u) (right : OPFact Q e o j v)
    (same : SameRow Q i j) : SameRow Q u v := by
  refine rc_induct (op_row_counts w left).1 (fun i => ∀ j u v,
    OPFact Q e o i u → OPFact Q e o j v → SameRow Q i j → SameRow Q u v)
    ?_ ?_ j u v left right same
  · intro i io j u v first second ij
    exact am_trans (op_fact_zero w first io)
      (am_rev (op_fact_zero w second (am_trans (am_rev ij) io)))
  intro i j hi ih ij k u v first second jk
  obtain ⟨x,old,jx⟩ := op_fact_strip w hi ij first
  obtain ⟨y,prev,ky⟩ := op_fact_strip w hi ((ag_rows w am_refl am_refl jk).mp ij) second
  exact am_congr w jx ky jk (ih i x y old prev am_refl)

theorem op_fact_edge (w : rw_marked Q e o f M D P)
    (left : OPFact Q e o a x) (right : OPFact Q e o b y)
    (ab : IntrinsicSum Q a b c) (whole : OPFact Q e o c z)
    (xy : am_mul Q e o x y t) (ao : SameRow Q a o) : CountDvd Q e o t z := by
  have bc := (rc_add_zero w ao).mp (an_swap w ab)
  have ty := am_congr w xy am_one_left (op_fact_zero w left ao) am_refl
  exact cd_move w (cd_self w (op_row_counts w right).2) (am_rev ty)
    (op_fact_unique w right whole bc)

/-- Remove a final step from the sum and its first summand. -/
theorem op_fact_pred (w : rw_marked Q e o f M D P)
    (ia : IntrinsicSum Q i e a) (kc : IntrinsicSum Q k e c)
    (ab : IntrinsicSum Q a b c) : IntrinsicSum Q i b k := by
  obtain ⟨s,bi⟩ := (an_group w).reversible.toProbeSum.total b i
  have sk := rc_injective w ((rc_add_step w ia bi).mp (an_swap w ab)) kc am_refl
  exact (ag_rows w am_refl am_refl sk).mp (an_swap w bi)

/-- Reinsert one removed factor on both sides of a division. -/
theorem op_fact_scale (w : rw_marked Q e o f M D P)
    (ax : am_mul Q e o a x u) (xy : am_mul Q e o x y i)
    (uy : am_mul Q e o u y t) (iz : CountDvd Q e o i z)
    (az : am_mul Q e o a z p) : CountDvd Q e o t p := by
  obtain ⟨v,hv,iv⟩ := iz
  exact ⟨v,hv,am_compose w (op_reassociate w ax xy uy) iv az⟩

#print axioms op_fact_unique
#print axioms op_fact_edge
#print axioms op_fact_pred
#print axioms op_fact_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
