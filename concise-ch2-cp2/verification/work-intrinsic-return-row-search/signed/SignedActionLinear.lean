import SignedPointGroup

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

/-- The identity of the point group is agreement of rows in any
    presentation of the pair. -/
theorem hs_point_rows (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (SameRow Q x y ↔ SameRow (Links K) x y) ∧
    (SameRow Q x y ↔ SameRow (KernelEdges K) x y) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  obtain ⟨_,_,_,_,_,g,k,l⟩ := au_criterion.mp (rax_solution_iff.mp (hs_both_inputs sol).1)
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := hs_comparison_unique w first second g k l
  exact ⟨rows x y,(rows x y).trans (((hs_face_edges (hs_face_of sol).1).row x y).symm)⟩

/-- It suffices to exhibit a total relation preserving pairing values
    and containing all names of its outputs. Coverage follows. -/
theorem hs_pair_to_action (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (total : ∀ x, ∃ y, R x y)
    (names : ∀ {x y z}, R x y → SameRow Q y z → R x z)
    (keep : ∀ {x y u v a}, R x u → R y v → ap_value Q e o x y a → ap_value Q e o u v a) :
    TableAction K R := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have test : hs_isometry K R := by
    refine ⟨total,?_⟩
    intro x y u v xu yv
    obtain ⟨z,⟨a,xy,s⟩,_⟩ := (ac_total w x y).1
    exact ⟨z,(first x y z).mpr ⟨a,xy,s⟩,(first u v z).mpr ⟨a,keep xu yv xy,s⟩⟩
  have act := hs_complete_action (hs_face_of sol).1 test
  have lift {x y : X} (h : R x y) : Chain R (SameRow (Links K)) x y := ⟨y,h,am_refl⟩
  have drop {x y : X} (h : Chain R (SameRow (Links K)) x y) : R x y := by
    obtain ⟨z,xz,zy⟩ := h
    exact names xz ((hs_point_rows w first second z y).1.mpr zy)
  refine ⟨total,?_,fun a b t => drop (act.respects a b (lift t)),
    fun u v => act.compares (lift u) (lift v)⟩
  intro y
  obtain ⟨x,h⟩ := act.onto y
  exact ⟨x,drop h⟩

theorem hs_action_linear (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (g : TableAction K R) :
    (∀ {x y u v a}, R x u → R y v → ap_value Q e o x y a → ap_value Q e o u v a) ∧
    (∀ {x y u}, R x y → R x u → SameRow Q y u) ∧
    (∀ {x y z u v p}, R x u → R y v → R z p → IntrinsicSum Q x y z → IntrinsicSum Q u v p) ∧
    (∀ {a x y u v}, R x u → R y v → am_mul Q e o a x y → am_mul Q e o a u v) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have h := hs_isometry_of (hs_face_of sol).1 g
  have both : ∀ {x y u v}, R x u → R y v → hs_match K L x y u v :=
    hs_both_from_one w first second g.total (.inl h.2)
  obtain ⟨_,rows,add,mul⟩ := hs_plane_rigid w g.total am_refl
    ((hs_table_rigid w first second g.total).1 both)
  exact ⟨fun a b => (hs_table_pair w first second g.total both a b).mp,
    fun a b => (rows _ _ _ _ a b).mp am_refl,
    fun a b c => (add _ _ _ _ _ _ a b c).mp,
    fun a b m => (mul _ _ _ _ _ _ (ad_axis w m) am_refl a b).mp m⟩

/-- Membership in the centre of the comparison group. This is the
    first part of the existing selection test, without a period. -/
def hs_central (K : X → X → X → Prop) (R : X → X → Prop) :=
  TableAction K R ∧
    ∀ T, TableAction K T → ∀ {x y u v}, T x u → T y v → (R x y ↔ R u v)

theorem hs_central_both (sol : rax_solution Q e K L) (R : X → X → Prop) :
    hs_central K R ↔ hs_central L R := by
  constructor
  · rintro ⟨g,c⟩
    exact ⟨(hs_same_group sol R).2.mp g,fun T t => c T ((hs_same_group sol T).2.mpr t)⟩
  rintro ⟨g,c⟩
  exact ⟨(hs_same_group sol R).2.mpr g,fun T t => c T ((hs_same_group sol T).2.mp t)⟩

theorem hs_selected_both (sol : rax_solution Q e K L) (R : X → X → Prop) :
    TableSelected K R ↔ TableSelected L R := by
  constructor
  · rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
    obtain ⟨h,d⟩ := (hs_central_both sol R).mp ⟨g,c⟩
    exact ⟨h,d,fun a b t u v p q r s => (hs_face_rows sol v a).mp (four a b t u v p q r s),
      x,y,z,xy,yz,fun eq => ne ((hs_face_rows sol z x).mpr eq)⟩
  rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
  obtain ⟨h,d⟩ := (hs_central_both sol R).mpr ⟨g,c⟩
  exact ⟨h,d,fun a b t u v p q r s => (hs_face_rows sol v a).mpr (four a b t u v p q r s),
    x,y,z,xy,yz,fun eq => ne ((hs_face_rows sol z x).mp eq)⟩

#print axioms hs_point_rows
#print axioms hs_pair_to_action
#print axioms hs_action_linear
#print axioms hs_central
#print axioms hs_central_both
#print axioms hs_selected_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
