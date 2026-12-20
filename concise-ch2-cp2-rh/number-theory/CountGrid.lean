import RHNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j z : X}

/-- Membership in every additive subgroup containing the unit and its
    quarter turn. The test uses only the three marks and the sum relation. -/
def TurnGrid (Q : X → X → Prop) (e o i z : X) : Prop :=
  ∀ S : X → Prop, S o → S e → S i →
    (∀ a b c, S a → S b → IntrinsicSum Q a b c → S c) →
    (∀ a b, S a → IntrinsicSum Q a b o → S b) → S z

/-- The closure test and the signed-coordinate description agree. -/
theorem grid_gaussian (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    TurnGrid Q e o i z ↔ Gaussian Q e o i z := by
  constructor
  · intro hz
    exact hz (Gaussian Q e o i) (gaussian_real w hi (.inl (rc_null am_refl)))
      (gaussian_real w hi (.inl (count_one w))) (gaussian_turn w hi)
      (fun _ _ _ => gaussian_add w) (fun _ _ => gaussian_neg w)
  exact fun hz => gaussian_span w hz

/-- Reversing the orientation leaves the generated subgroup unchanged. -/
theorem grid_change (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) (hj : Turn Q e o j) :
    TurnGrid Q e o i z ↔ TurnGrid Q e o j z :=
  ⟨fun hz => (grid_gaussian w hj).mpr (gaussian_change w hi hj ((grid_gaussian w hi).mp hz)),
   fun hz => (grid_gaussian w hi).mpr (gaussian_change w hj hi ((grid_gaussian w hj).mp hz))⟩

/-- On a fixed row the trace doubles both the row and its real coordinate.
    Cancelling the doubling identifies the rows even when names repeat. -/
theorem grid_whole (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    Whole Q e o z ↔ TurnGrid Q e o i z ∧ am_star Q e o z z := by
  constructor
  · exact fun hz => ⟨(grid_gaussian w hi).mpr (gaussian_real w hi hz),whole_real w hz⟩
  rintro ⟨hz,zz⟩
  obtain ⟨a,b,u,ha,hb,ib,au⟩ := (grid_gaussian w hi).mp hz
  obtain ⟨t,sum⟩ := (an_group w).reversible.toProbeSum.total z z
  have aa := gaussian_trace w hi ha hb ib au zz sum
  have az := ri_half_unique w aa sum am_refl
  rcases ha with count|⟨n,hn,na⟩
  · exact .inl (count_move w count az)
  exact .inr ⟨n,hn,(ag_rows w am_refl az am_refl).mp na⟩

/-- Nonnegativity uses a square root on the ambient fixed axis.
    Only the square itself has to lie in the generated subgroup. -/
theorem grid_count (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    rc_count Q e o z ↔ TurnGrid Q e o i z ∧ ro_real_square Q e o z := by
  constructor
  · exact fun hz => ⟨((grid_whole w hi).mp (.inl hz)).1,roc_nonnegative w hz⟩
  rintro ⟨hz,sq⟩
  have self : am_star Q e o z z := by
    obtain ⟨a,real,aa⟩ := sq
    exact ac_star_product w real real aa aa
  rcases (grid_whole w hi).mpr ⟨hz,self⟩ with count|⟨n,hn,nz⟩
  · exact count
  exact rc_null (ro_proper w (roc_nonnegative w hn) sq nz).2

/-- The opposite of the unit separates signed counts from counts.
    The turn itself separates the grid from its fixed rows. -/
theorem grid_strict (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    (∃ n, Whole Q e o n ∧ ¬ rc_count Q e o n) ∧ TurnGrid Q e o i i ∧ ¬ Whole Q e o i := by
  have gi := (grid_gaussian w hi).mpr (gaussian_turn w hi)
  obtain ⟨n,en,ii⟩ := hi
  exact ⟨⟨n,.inr ⟨e,count_one w,en⟩,fun hn =>
    am_one_live w (ro_proper w (ro_unit w).1 (roc_nonnegative w hn) en).1⟩,
    gi,fun h => an_no_real_root w en ii (whole_real w h)⟩

#print axioms TurnGrid
#print axioms grid_gaussian
#print axioms grid_change
#print axioms grid_whole
#print axioms grid_count
#print axioms grid_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
