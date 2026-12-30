import RHRowInterpolate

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

/-- A comparison is allowed only within one row. Alternate the
    argument held fixed by reading the transposed cell on even moves. -/
def RowCompletion (W : X → X → X → Prop) (x y u v : X) :=
  ∃ p q, W x y p ∧ W p x q ∧ W q p v ∧ W v q u

/-- The adjoint supplies column comparisons, including singular cells. -/
theorem row_transpose (face : hs_face K) (hit : ∃ z, K x y z ∧ K u v z) :
    ∃ z, K y x z ∧ K v u z := by
  obtain ⟨z,xy,uv⟩ := hit
  obtain ⟨_,s|s⟩ := hs_face_runs.mp face
  · obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
    obtain ⟨a,yx,_⟩ := (ac_total w y x).1
    obtain ⟨b,vu,_⟩ := (ac_total w v u).1
    have r := repeat_mirror w k l (.inl ⟨xy,(k _ _ _).mpr yx⟩)
    have t := repeat_mirror w k l (.inl ⟨uv,(k _ _ _).mpr vu⟩)
    exact ⟨a,(k _ _ _).mpr yx,(k _ _ _).mpr
      ((ac_move w am_refl am_refl (am_star_congr w t r am_refl)).1 vu)⟩
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨a,yx,_⟩ := (ac_total w y x).2
  obtain ⟨b,vu,_⟩ := (ac_total w v u).2
  have r := repeat_mirror w k l (.inr ⟨xy,(l _ _ _).mpr yx⟩)
  have t := repeat_mirror w k l (.inr ⟨uv,(l _ _ _).mpr vu⟩)
  exact ⟨a,(l _ _ _).mpr yx,(l _ _ _).mpr
    ((ac_move w am_refl am_refl (am_star_congr w t r am_refl)).2 vu)⟩

theorem row_transfer (face : hs_face K) (xy : K x y z) (hit : ∃ a, K x y a ∧ K u v a) :
    K u v z := by
  obtain ⟨e,s|s⟩ := hs_face_runs.mp face
  · exact (act_read s _ _ _).1.mp (((anchor_actions s _ _ _ _).1.mp hit e z).mp
      ((act_read s _ _ _).1.mpr xy))
  exact (act_read s _ _ _).2.mp (((anchor_actions s _ _ _ _).2.mp hit e z).mp
    ((act_read s _ _ _).2.mpr xy))

/-- The two endpoint readings may have different cubic preimages.
    Preserve the first up to the middle cell and the second thereafter. -/
theorem row_path (face : hs_face K) (xy : K x y z) (uv : K u v z) :
    ∃ p q, K x p z ∧ K q p z ∧ K q v z := by
  obtain ⟨_,s|s⟩ := hs_face_runs.mp face
  · obtain ⟨_,_,_,_,_,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    obtain ⟨a,xa,az⟩ := (k _ _ _).mp xy
    obtain ⟨b,ub,bz⟩ := (k _ _ _).mp uv
    obtain ⟨p,q,xp,qp,qv⟩ := row_interpolate w xa ub
    exact ⟨p,q,(k _ _ _).mpr ⟨a,xp,az⟩,(k _ _ _).mpr ⟨a,qp,az⟩,(k _ _ _).mpr ⟨b,qv,bz⟩⟩
  obtain ⟨_,_,_,_,_,w,_,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨a,c,d,xa,rest⟩ := (l _ _ _).mp xy
  obtain ⟨b,g,h,ub,last⟩ := (l _ _ _).mp uv
  obtain ⟨p,q,xp,qp,qv⟩ := row_interpolate w xa ub
  exact ⟨p,q,(l _ _ _).mpr ⟨a,c,d,xp,rest⟩,(l _ _ _).mpr ⟨a,c,d,qp,rest⟩,
    (l _ _ _).mpr ⟨b,g,h,qv,last⟩⟩

/-- Four within-row comparisons recover all coincidences on either face. -/
theorem row_complete (face : hs_face K) (cells : ∀ x y t, U x y t ↔ ∃ z, K x y z ∧ K x t z)
    (x y u v : X) : RowCompletion U x y u v ↔ ∃ z, K x y z ∧ K u v z := by
  constructor
  · rintro ⟨p,q,a,b,c,d⟩
    obtain ⟨z,xy,xp⟩ := (cells _ _ _).mp a
    have qp := row_transfer face xp (row_transpose face ((cells _ _ _).mp b))
    have qv := row_transfer face qp ((cells _ _ _).mp c)
    exact ⟨z,xy,row_transfer face qv (row_transpose face ((cells _ _ _).mp d))⟩
  rintro ⟨z,xy,uv⟩
  obtain ⟨p,q,xp,qp,qv⟩ := row_path face xy uv
  exact ⟨p,q,(cells _ _ _).mpr ⟨z,xy,xp⟩,(cells _ _ _).mpr (row_transpose face ⟨z,xp,qp⟩),
    (cells _ _ _).mpr ⟨z,qp,qv⟩,(cells _ _ _).mpr (row_transpose face ⟨z,qv,uv⟩)⟩

#print axioms RowCompletion
#print axioms row_transpose
#print axioms row_transfer
#print axioms row_path
#print axioms row_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
