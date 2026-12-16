import SignedOneTable
import SignedReadBoth
import SignedBallDirection
import SignedComparison
import NativeFrameTable
import NativeStateSymmetryGroup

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

/-- The choice of table is global. The same test works for a
    symmetry or for an action reversing the order in every cell. -/
theorem hs_single_laws (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    (((∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L u v z)) ↔
      (∀ {x y u v}, R x u → R y v → hs_match K L x y u v)) ∧
    (((∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K v u z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L v u z)) ↔
      (∀ {x y u v}, R x u → R y v → hs_match K L x y v u)) :=
  ⟨⟨fun h => hs_both_from_one w first second all h,fun h => .inl (fun a b => (h a b).1)⟩,
   ⟨fun h => hs_reverse_from_one w first second all h,fun h => .inl (fun a b => (h a b).1)⟩⟩

theorem hs_face_edges (face : hs_face K) : Equivalent (KernelEdges K) (Links K) := by
  obtain ⟨e,o,f,M,D,P,Z,w,p,h⟩ := hs_single_channel.mp face
  obtain ⟨r,rr,move⟩ := hs_response_scale w p
  have re := (hs_scale_exact w p move h rr).mp (fun _ _ => Iff.rfl)
  have nz : ¬ SameRow (Links K) r o := fun ro => am_one_live w (am_trans (am_rev re) ro)
  intro x y
  have rx : am_mul (Links K) e o r x x := am_move w am_one_left (am_rev re) am_refl am_refl
  exact (hs_scaled_edge w p move h rx).trans ⟨fun a => a.resolve_left nz,Or.inr⟩

theorem hs_face_cells (face : hs_face K) : KeepsLabels K (SameRow (Links K)) := by
  intro x y u v xu yv z
  obtain ⟨e,s|s⟩ := hs_face_runs.mp face
  · obtain ⟨o,f,M,D,P,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact (k x y z).trans (Iff.trans
      ⟨(ac_move w xu yv am_refl).1,(ac_move w (am_rev xu) (am_rev yv) am_refl).1⟩ (k u v z).symm)
  obtain ⟨o,f,M,D,P,w,_,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact (l x y z).trans (Iff.trans
    ⟨(ac_move w xu yv am_refl).2,(ac_move w (am_rev xu) (am_rev yv) am_refl).2⟩ (l u v z).symm)

/-- A total relation need only exhibit one common output per cell. -/
def hs_isometry (K : X → X → X → Prop) (R : X → X → Prop) :=
  (∀ x, ∃ u, R x u) ∧ (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z)

theorem hs_isometry_of (face : hs_face K) (a : TableAction K R) : hs_isometry K R := by
  obtain ⟨e,o,f,M,D,P,Z,w,p,h⟩ := hs_single_channel.mp face
  refine ⟨a.total,?_⟩
  intro x y u v xu yv
  obtain ⟨z,t⟩ := hs_either_total w p (hs_forget_direction h) x y
  exact ⟨z,t,(a.compares xu yv z).mp t⟩

theorem hs_joint_action (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L u v z)) :
    (∀ u, ∃ x v, R x v ∧ SameRow Q v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    KeepsLabels K R ∧ KeepsLabels L R := by
  have both : ∀ {x y u v}, R x u → R y v → hs_match K L x y u v :=
    hs_both_from_one w first second all hits
  have law := (hs_table_iff w first second all).mp both
  obtain ⟨cover,rows,_⟩ := hs_plane_rigid w all am_refl ((hs_table_rigid w first second all).1 both)
  have cells : ∀ {x y u v}, R x u → R y v →
      (∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z) := by
    intro x y u v xu yv
    have au : hs_extend Q e (SameRow Q) R (e,x) (e,u) := ⟨am_unit,am_refl,xu⟩
    have bv : hs_extend Q e (SameRow Q) R (e,y) (e,v) := ⟨am_unit,am_refl,yv⟩
    exact (hp_ordered_cells w first second law au bv).2
  exact ⟨cover,rows,fun a b => (cells a b).1,fun a b => (cells a b).2⟩

theorem hs_single_data (face : hs_face K) (h : hs_isometry K R) :
    (∀ u, ∃ x v, R x v ∧ SameRow (Links K) v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow (Links K) x y ↔ SameRow (Links K) u v)) ∧
    KeepsLabels K R := by
  obtain ⟨e,s|s⟩ := hs_face_runs.mp face
  · obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
    obtain ⟨a,b,c,_⟩ := hs_joint_action w k l h.1 (.inl h.2)
    exact ⟨a,b,c⟩
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨a,b,_,c⟩ := hs_joint_action w k l h.1 (.inr h.2)
  exact ⟨a,b,c⟩

/-- Include every representative of each output row. Coverage,
    invariance under input representatives and all labels follow. -/
theorem hs_complete_action (face : hs_face K) (h : hs_isometry K R) :
    TableAction K (Chain R (SameRow (Links K))) := by
  obtain ⟨cover,rows,labels⟩ := hs_single_data face h
  have d := hs_face_edges face
  constructor
  · intro x
    obtain ⟨u,xu⟩ := h.1 x
    exact ⟨u,u,xu,am_refl⟩
  · exact cover
  · rintro x y u v xu yv ⟨p,xp,py⟩
    obtain ⟨q,uq⟩ := h.1 u
    have pq := (rows x u p q xp uq).mp ((d.row x u).mp xu)
    exact ⟨q,uq,am_trans (am_rev pq) (am_trans py ((d.row y v).mp yv))⟩
  rintro x y u v ⟨p,xp,pu⟩ ⟨q,yq,qv⟩ z
  exact (labels xp yq z).trans (hs_face_cells face pu qv z)

theorem hs_completion_iff (face : hs_face K) (R : X → X → Prop) :
    hs_isometry K R ↔ TableAction K (Chain R (SameRow (Links K))) := by
  refine ⟨hs_complete_action face,?_⟩
  intro h
  have g := hs_isometry_of face h
  constructor
  · intro x
    obtain ⟨_,u,xu,_⟩ := h.total x
    exact ⟨u,xu⟩
  intro x y u v xu yv
  exact g.2 (x := x) (y := y) (u := u) (v := v) ⟨u,xu,am_refl⟩ ⟨v,yv,am_refl⟩

/-- A total relation contained in an action already determines
    that action. Only the output names have to be filled in. -/
theorem hs_completion_unique (face : hs_face K) (all : ∀ x, ∃ u, R x u)
    (a : TableAction K S) (contains : ∀ x u, R x u → S x u) (x y : X) :
    S x y ↔ Chain R (SameRow (Links K)) x y := by
  constructor
  · intro xy
    obtain ⟨u,xu⟩ := all x
    have rows := (hs_single_data face (hs_isometry_of face a)).2.1
    exact ⟨u,xu,(rows x x u y (contains x u xu) xy).mp am_refl⟩
  rintro ⟨u,xu,uy⟩
  exact a.respects am_refl (((hs_face_edges face).row u y).mpr uy) (contains x u xu)

#print axioms hs_single_laws
#print axioms hs_face_edges
#print axioms hs_face_cells
#print axioms hs_isometry
#print axioms hs_isometry_of
#print axioms hs_joint_action
#print axioms hs_single_data
#print axioms hs_complete_action
#print axioms hs_completion_iff
#print axioms hs_completion_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
