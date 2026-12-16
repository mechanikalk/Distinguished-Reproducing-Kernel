import SignedDualExpansion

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

/-- The last endpoint distinguishes multiplication, the adjoint and
    the reciprocal. All three use the same paired motions. -/
theorem hs_group_operations (w : rw_marked Q e o f M D P)
    (zero : ∀ x, hs_half K x x ↔ SameRow Q x o)
    (pair : ∀ H J, hs_guided K H J ↔ pmv_pair Q H J) :
    (∀ a x y, am_mul Q e o a x y ↔
      (hs_half K a a ∧ hs_half K y y) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ H x y) ∧
    (∀ a b, am_star Q e o a b ↔
      (hs_half K a a ∧ hs_half K b b) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ J b e) ∧
    (∀ a b, ac_recip Q e o a b ↔
      (hs_half K a a ∧ hs_half K b b) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ H b e) := by
  refine ⟨?_,?_,?_⟩
  · intro a x y
    constructor
    · rintro (⟨ao,yo⟩|⟨H,J,p,ea,xy⟩)
      · exact .inl ⟨(zero a).mpr ao,(zero y).mpr yo⟩
      exact .inr ⟨H,J,(pair H J).mpr p,ea,xy⟩
    rintro (⟨ao,yo⟩|⟨H,J,p,ea,xy⟩)
    · exact .inl ⟨(zero a).mp ao,(zero y).mp yo⟩
    exact .inr ⟨H,J,(pair H J).mp p,ea,xy⟩
  · intro a b
    constructor
    · rintro (⟨ao,bo⟩|⟨H,J,p,ea,be⟩)
      · exact .inl ⟨(zero a).mpr ao,(zero b).mpr bo⟩
      exact .inr ⟨H,J,(pair H J).mpr p,ea,be⟩
    rintro (⟨ao,bo⟩|⟨H,J,p,ea,be⟩)
    · exact .inl ⟨(zero a).mp ao,(zero b).mp bo⟩
    exact .inr ⟨H,J,(pair H J).mp p,ea,be⟩
  intro a b
  constructor
  · rintro (⟨ao,bo⟩|m)
    · exact .inl ⟨(zero a).mpr ao,(zero b).mpr bo⟩
    rcases m with ⟨_,eo⟩|⟨H,J,p,ea,be⟩
    · exact (am_one_live w eo).elim
    exact .inr ⟨H,J,(pair H J).mpr p,ea,be⟩
  rintro (⟨ao,bo⟩|⟨H,J,p,ea,be⟩)
  · exact .inl ⟨(zero a).mp ao,(zero b).mp bo⟩
  exact .inr (.inr ⟨H,J,(pair H J).mp p,ea,be⟩)

theorem hs_dual_cell (w : rw_marked Q e o f M D P)
    (unit : ∀ i, hs_unit K i ↔ SameRow Q e i)
    (half : ∀ x y, hs_half K x y ↔ IntrinsicSum Q x y o)
    (pair : ∀ H J, hs_guided K H J ↔ pmv_pair Q H J) :
    hs_dual K x y z ↔ ∃ v t, IntrinsicSum Q x v o ∧ K v y t ∧ ac_recip Q e o t z := by
  refine hs_dual_formula.trans ?_
  have zero (a) : hs_half K a a ↔ SameRow Q a o :=
    (half a a).trans ⟨fun h => (an_fixed w h).mp am_refl,
      fun ao => (ag_rows w ao ao am_refl).mpr ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  constructor
  · rintro ⟨i,v,t,u,xv,vy,h⟩
    refine ⟨v,t,(half x v).mp xv,vy,?_⟩
    rcases h with ⟨a,b⟩|⟨H,J,p,it,zi⟩
    · exact .inl ⟨(zero t).mp a,(zero z).mp b⟩
    have r : ac_recip Q i o t z := .inr (.inr ⟨H,J,(pair H J).mp p,it,zi⟩)
    exact hs_rebase_recip w (am_rev ((unit i).mp u)) am_refl r
  rintro ⟨v,t,xv,vy,tz⟩
  exact ⟨e,v,t,(unit e).mpr am_refl,(half x v).mpr xv,vy,
    ((hs_group_operations w zero pair).2.2 t z).mp tz⟩

theorem hs_group_duality (sol : rax_solution Q e K L) :
    (∀ x y z, hs_dual K x y z ↔ L x y z) ∧ (∀ x y z, hs_dual L x y z ↔ K x y z) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have half := hs_group_opposite w k l
  have other (x y) := (hs_half_both sol x y).symm.trans (half x y)
  constructor
  · intro x y z
    refine (hs_dual_cell w (fun _ => hs_unit_iff w k) half
      (fun _ _ => (hs_guided_iff w k l _ _).1)).trans (Iff.trans ?_ (l x y z).symm)
    constructor
    · rintro ⟨v,t,xv,vy,tz⟩
      exact (hs_opposite_cells w xv).mpr ⟨t,(k v y t).mp vy,tz⟩
    intro h
    obtain ⟨v,xv,_⟩ := (an_group w).inverse x
    obtain ⟨t,vy,tz⟩ := (hs_opposite_cells w xv).mp h
    exact ⟨v,t,xv,(k v y t).mpr vy,tz⟩
  intro x y z
  refine (hs_dual_cell w (fun _ => hs_partner_unit w l) other
    (fun _ _ => (hs_guided_iff w k l _ _).2)).trans (Iff.trans ?_ (k x y z).symm)
  constructor
  · rintro ⟨v,t,xv,vy,tz⟩
    exact (hs_opposite_back w xv).mpr ⟨t,(l v y t).mp vy,tz⟩
  intro h
  obtain ⟨v,xv,_⟩ := (an_group w).inverse x
  obtain ⟨t,vy,tz⟩ := (hs_opposite_back w xv).mp h
  exact ⟨v,t,xv,(l v y t).mpr vy,tz⟩

/-- Changing which names realize a table requires a fresh application
    of the result. Pointwise agreement alone is never promoted to
    equality of predicates. -/
theorem hs_group_twice (face : hs_face K) :
    hs_face (hs_dual K) ∧ (∀ x y z, hs_dual K x y z ↔ hs_mate K x y z) ∧
      (∀ x y z, hs_dual (hs_dual K) x y z ↔ K x y z) := by
  obtain ⟨e,h|h⟩ := hs_face_runs.mp face
  · have k := (hs_group_duality h).1
    have run := hs_replace_tables h (fun _ _ _ => Iff.rfl) k
    exact ⟨(hs_face_of run).2,k,(hs_group_duality run).2⟩
  have l := (hs_group_duality h).2
  have run := hs_replace_tables h l (fun _ _ _ => Iff.rfl)
  exact ⟨(hs_face_of run).1,l,(hs_group_duality run).1⟩

#print axioms hs_group_operations
#print axioms hs_dual_cell
#print axioms hs_group_duality
#print axioms hs_group_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
