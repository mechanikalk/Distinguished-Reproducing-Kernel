import SignedTurnLabels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

open Concise.ContactInput (edgeReturn)

/-- Read a valid table in the contact presentation of its alteration.
    No response law for U has been assumed. -/
theorem hs_test_presentation (k : hs_face K) (s : hs_same_tests K U) :
    ∃ e o f M D P, rw_marked (Links U) e o f M D P ∧
      hs_channel (Links U) e o (rmv (Links U) e o) K ∧
      (∀ x y, hs_half K x y ↔ IntrinsicSum (Links U) x y o) ∧
      (∀ H J, hs_guided K H J ↔ pmv_pair (Links U) H J) := by
  have d := s.2.2.1
  obtain ⟨e,h|h⟩ := hs_face_runs.mp k
  · have sol : rax_solution (Links U) e K (hs_mate K) := (hs_input_faces h).mpr (.inl d.reverse)
    obtain ⟨o,f,M,D,P,w,a,b⟩ := au_criterion.mp (rax_solution_iff.mp sol)
    have off : ¬ Links U e e := fun t => (hs_face_order sol).1 ((d e e).mpr t)
    exact ⟨e,o,f,M,D,P,w,(hs_standard_direction w).mpr (.inl ⟨off,a⟩),
      hs_group_opposite w a b,fun H J => (hs_guided_iff w a b H J).1⟩
  have sol : rax_solution (Links U) e (hs_mate K) K := (hs_input_faces h).mpr (.inr d.reverse)
  obtain ⟨o,f,M,D,P,w,a,b⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have on := (d e e).mp (hs_face_order sol).2
  exact ⟨e,o,f,M,D,P,w,(hs_standard_direction w).mpr (.inr ⟨on,b⟩),
    fun x y => (hs_half_both sol x y).symm.trans (hs_group_opposite w a b x y),
    fun H J => (hs_guided_iff w a b H J).2⟩

/-- The geometric mate and the symmetry readout agree even here.
    The diagonal rule also fixes U. It only classifies tables on
    the independently specified response domain. -/
theorem hs_survives (k : hs_face K) (s : hs_same_tests K U) :
    edgeReturn (Links U) ∧ (∀ x y z, hs_dual U x y z ↔ hs_mate U x y z) ∧
    (∀ x y z, hs_resolve U x y z ↔ U x y z) := by
  obtain ⟨e,o,f,M,D,P,w,c,half,pair⟩ := hs_test_presentation k s
  have marks (j i) : ConstantRow U j i ↔ SameRow (Links U) j o ∧ SameRow (Links U) e i :=
    (s.1 j i).symm.trans (hs_standard_marks w c)
  have unit (i) : hs_unit K i ↔ SameRow (Links U) e i :=
    ⟨fun ⟨_,u⟩ => ((hs_standard_marks w c).mp u).2,
      fun ei => ⟨o,(hs_standard_marks w c).mpr ⟨am_refl,ei⟩⟩⟩
  have diag := s.2.2.2.2.2.2.2
  refine ⟨hs_face_input.mpr ⟨K,k,s.2.2.1.reverse⟩,
    fun _ _ _ => (hs_same_dual_cell w s unit half pair).trans (hs_mate_cell w marks).symm,?_⟩
  intro x y z
  constructor
  · rintro ⟨i,j,a,b,m,h,n,v,q⟩
    obtain ⟨jo,ei⟩ := (marks j i).mp m
    have out := (hs_diagonal_names w c ei (am_rev jo) h n ((diag a b).mpr v)).1
    exact (q.resolve_right (fun t => out t.1)).2
  intro hit
  obtain ⟨a,h,n⟩ := rball_nonzero w
  obtain ⟨b,v⟩ := hs_either_total w (rpb_realizes w).1 (hs_forget_direction c) a a
  exact ⟨e,o,a,b,(marks o e).mpr ⟨am_refl,am_refl⟩,h,n,(diag a b).mp v,
    .inl ⟨(hs_diagonal_names w c am_refl am_refl h n v).1,hit⟩⟩

/-- No other marked chart on the same incidence can produce this
    alteration by one of the two exact response directions. -/
theorem hs_response_excluded (k : hs_face K) (s : hs_same_tests K U) (bad : ¬ hs_face U) :
    ¬ ∃ e o f M D P Z, rw_marked (Links U) e o f M D P ∧
      rpb_test (Links U) o Z ∧ hs_either (Links U) e o Z U := by
  rintro ⟨e,o,f,M,D,P,Z,w,p,h⟩
  exact bad ((hs_fixed_face w p h).mpr (hs_survives k s).2.2)

#print axioms hs_test_presentation
#print axioms hs_survives
#print axioms hs_response_excluded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
