import RHCancelDatum
import RHFrameOrbit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- All normalized placements can be read before choosing a unit.
    The two alternatives allow either presentation of the contact table. -/
theorem act_unit (s : rax_solution Q e K L) (zero : Origin Q o) :
    (∃ U V, rax_solution Q i U V) ↔ Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i := by
  obtain ⟨p,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have op := (am_is_zero w).mp zero
  apply Iff.trans (un_support.symm.trans ((un_mark_norm w).trans (un_level w)))
  exact or_congr Iff.rfl (exists_congr fun _ =>
    and_congr (ag_rows w am_refl am_refl (am_rev op)) Iff.rfl)

/-- On the contact presentation with a loop at the mark,
    the admissible marks are exactly the diagonal contacts. -/
theorem act_loop (s : rax_solution Q e K L) (loop : Q e e) :
    (∃ U V, rax_solution Q i U V) ↔ Q i i := by
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact un_support.symm.trans ((un_mark_norm w).trans
    ⟨fun h => (ap_contact h).mpr loop,fun hit => (un_level w).mpr (.inl hit)⟩)

/-- A single motion can move to any other unit and preserve both
    input comparisons with their original values held fixed. -/
theorem act_orbit (s : rax_solution Q e K L) :
    (∃ U V, rax_solution Q i U V) ↔ ∃ R, Bridge Q Q R ∧ TableAction K R ∧ TableAction L R ∧ R e i := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  constructor
  · intro atI
    have ii := (un_mark_norm w).mp (un_support.mpr atI)
    obtain ⟨R,g,h,ei⟩ := (shell_orbit w k l (ap_scalar w am_unit) (y:=i)).2.1.mp ii
    refine ⟨R,⟨g.total,g.onto,?_⟩,g,h,ei⟩
    intro x y u v xu yv
    obtain ⟨_,a,_⟩ := ap_total w x y
    exact (ap_contact a).trans (ap_contact ((hs_action_linear w k l g).1 xu yv a)).symm
  rintro ⟨_,_,g,_,ei⟩
  exact un_support.mp ((un_mark_norm w).mpr
    ((hs_action_linear w k l g).1 ei ei (ap_scalar w am_unit)))

/-- A second unit occurs even on the same direction, with the same
    uniqueness of names on that direction when it was available. -/
theorem act_opposite (s : rax_solution Q e K L) :
    ∃ i U V, rax_solution Q i U V ∧ ¬ Contact.Row Q e i ∧
      (DistinctAxis Q e → DistinctAxis Q i) ∧
      ¬ ((∀ x y a, K x y a ↔ U x y a) ∧ (∀ x y a, L x y a ↔ V x y a)) := by
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨i,ei,_⟩ := (an_group w).inverse e
  have m := (an_map w).1
  have d : Bridge Q Q (po_neg Q o) := ⟨m.1.1,m.1.2.1,m.2.2⟩
  obtain ⟨U,V,t⟩ := un_support.mp (rw_transfer d ei (un_support.mpr ⟨K,L,s⟩))
  have ne := an_distinct w ei
  refine ⟨i,U,V,t,ne,?_,fun eq =>
    ne ((calibration_unique s t (fun _ _ _ => Iff.rfl)).mpr eq)⟩
  intro pin x y r row
  exact pin (rw_exact pin (total_aligned_flip
    ((m.1.2.2 ei x).mpr (total_aligned_flip (rw_align r))))) row

#print axioms act_unit
#print axioms act_loop
#print axioms act_orbit
#print axioms act_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
