import CountGrid
import CountField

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

/-- Fractions of grid rows. Neither integers nor counts appear in the
    definition of the grid or in the choice of denominator. -/
def GridRatio (Q : X → X → Prop) (e o i x : X) : Prop :=
  ∃ d n, TurnGrid Q e o i d ∧ (¬ SameRow Q d o) ∧ TurnGrid Q e o i n ∧ am_mul Q e o d x n

/-- Rationalize the denominator of a fixed grid fraction. For d x = n
    the norm of d clears x to the fixed grid element conjugate(d) n. -/
theorem grid_field (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    UnitField Q e o x ↔ GridRatio Q e o i x ∧ am_star Q e o x x := by
  constructor
  · intro hx
    have rat := (field_rational w).mp hx
    refine ⟨?_,zr_real w rat⟩
    obtain ⟨d,n,hd,nd,hn,dx⟩ := rat
    exact ⟨d,n,((grid_whole w hi).mp (.inl hd)).1,nd,((grid_whole w hi).mp hn).1,dx⟩
  rintro ⟨⟨d,n,hd,nd,hn,dx⟩,xx⟩
  have gd := (grid_gaussian w hi).mp hd
  obtain ⟨a,norm,ha⟩ := gaussian_norm w hi gd
  have na := fun h => nd ((norm_zero w norm).mp h)
  obtain ⟨c,dc,prod⟩ := norm
  have gc := gaussian_star w hi gd dc
  have rc := gaussian_axis w gc
  obtain ⟨b,cn,_⟩ := am_total w rc n
  have ax := am_compose w (aq_comm w prod rc) dx cn
  have gb := gaussian_mul w hi gc ((grid_gaussian w hi).mp hn) cn
  have hb := (grid_whole w hi).mpr
    ⟨(grid_gaussian w hi).mpr gb,ac_star_product w (rc_self w ha) xx ax ax⟩
  exact (field_rational w).mpr ⟨a,b,ha,na,hb,ax⟩

/-- The proposed grid, fixed fractions, unit steps route gives exactly
    the counts, including when distinct names represent the same row. -/
theorem grid_ratio_steps (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    UnitSteps Q e o (fun a => GridRatio Q e o i a ∧ am_star Q e o a a) x ↔
      rc_count Q e o x :=
  steps_inside (fun _ ha =>
    (grid_field w hi).mp ((field_rational w).mpr (zr_whole w (.inl ha))))

theorem grid_field_intersection (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    Whole Q e o x ↔ TurnGrid Q e o i x ∧ UnitField Q e o x :=
  ⟨fun h => ⟨((grid_whole w hi).mp h).1,(field_rational w).mpr (zr_whole w h)⟩,
   fun h => (grid_whole w hi).mpr ⟨h.1,((grid_field w hi).mp h.2).2⟩⟩

/-- The half-unit and the quarter-turn witness both strict differences. -/
theorem grid_field_separate (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    (∃ h, IntrinsicSum Q h h e ∧ UnitField Q e o h ∧ ¬ TurnGrid Q e o i h) ∧
    TurnGrid Q e o i i ∧ ¬ UnitField Q e o i := by
  obtain ⟨_,gi,ni⟩ := grid_strict w hi
  refine ⟨?_,gi,fun ri => ni ((grid_field_intersection w hi).mpr ⟨gi,ri⟩)⟩
  obtain ⟨a,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have ha := rc_succ (count_one w) ee
  have fa := (field_rational w).mpr (zr_whole w (.inl ha))
  obtain ⟨h,fh,ah,_⟩ := field_inverse w fa (roc_live w (count_one w) ee)
  have hh := (ri_double w ee).mp ah
  refine ⟨h,hh,fh,?_⟩
  intro gh
  rcases (grid_field_intersection w hi).mpr ⟨gh,fh⟩ with ch|⟨n,hn,nh⟩
  · have live : ¬ SameRow Q h o := fun z => am_one_live w ((am_zero w ah).mpr (.inr z))
    rcases count_partition w ch ch hh with h|h
    · exact live h.1
    exact live h.2
  obtain ⟨m,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  exact am_one_live w (ro_proper w (roc_nonnegative w (count_add w hn hn nn))
    (ro_unit w).1 (raq_neg_add w nh nh nn hh)).2

#print axioms GridRatio
#print axioms grid_field
#print axioms grid_ratio_steps
#print axioms grid_field_intersection
#print axioms grid_field_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
