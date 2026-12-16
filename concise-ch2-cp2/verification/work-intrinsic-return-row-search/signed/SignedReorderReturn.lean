import SignedReorder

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

theorem hs_same_dual_cell (w : rw_marked Q e o f M D P)
    (same : hs_same_tests K U)
    (unit : ∀ i, hs_unit K i ↔ SameRow Q e i)
    (half : ∀ x y, hs_half K x y ↔ IntrinsicSum Q x y o)
    (pair : ∀ H J, hs_guided K H J ↔ pmv_pair Q H J) :
    hs_dual U x y z ↔ ∃ v t, IntrinsicSum Q x v o ∧ U v y t ∧ ac_recip Q e o t z := by
  obtain ⟨marks,_,_,_,_,neg,scale,_⟩ := same
  refine hs_dual_cell w ?_ (fun a b => (neg a b).symm.trans (half a b))
    (fun H J => (scale H J).symm.trans (pair H J))
  intro i
  refine Iff.trans ?_ (unit i)
  exact ⟨fun ⟨j,h⟩ => ⟨j,(marks j i).mpr h⟩,fun ⟨j,h⟩ => ⟨j,(marks j i).mp h⟩⟩

/-- A set of labels closed under reciprocal can switch its order on
    both faces. The opposite input moves across the ordered pair. -/
theorem hs_reorder_dual (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (pick : ∀ z, B z ∨ ¬ B z)
    (eq : ∀ x y z, U x y z ↔ hs_reorder B K x y z)
    (inv : ∀ {a b}, ac_recip Q e o a b → (B a ↔ B b))
    (read : ∀ x y z, L x y z ↔ ∃ v t, IntrinsicSum Q x v o ∧ K v y t ∧ ac_recip Q e o t z)
    (other : ∀ x y z, hs_dual U x y z ↔ ∃ v t, IntrinsicSum Q x v o ∧ U v y t ∧ ac_recip Q e o t z)
    (x y z : X) : hs_dual U x y z ↔ hs_reorder B L x y z := by
  refine (other x y z).trans ?_
  rcases pick z with h|h
  · refine Iff.trans ?_ (hs_reorder_at (K := L) (U := hs_reorder B L)
      (fun _ _ _ => Iff.rfl) h).symm
    refine Iff.trans ?_ (read y x z).symm
    constructor
    · rintro ⟨v,t,xv,g,tz⟩
      obtain ⟨u,yu,_⟩ := (an_group w).inverse y
      have yv := (hs_reorder_at eq ((inv tz).mpr h)).mp g
      exact ⟨u,t,yu,hs_slide_cell w face yu (an_swap w xv) yv,tz⟩
    rintro ⟨u,t,yu,g,tz⟩
    obtain ⟨v,xv,_⟩ := (an_group w).inverse x
    have yv := hs_slide_cell w face (an_swap w yu) xv g
    exact ⟨v,t,xv,(hs_reorder_at eq ((inv tz).mpr h)).mpr yv,tz⟩
  refine Iff.trans ?_ (hs_reorder_off (K := L) (U := hs_reorder B L)
    (fun _ _ _ => Iff.rfl) h).symm
  refine Iff.trans ?_ (read x y z).symm
  constructor
  · rintro ⟨v,t,xv,g,tz⟩
    exact ⟨v,t,xv,(hs_reorder_off eq (fun p => h ((inv tz).mp p))).mp g,tz⟩
  rintro ⟨v,t,xv,g,tz⟩
  exact ⟨v,t,xv,(hs_reorder_off eq (fun p => h ((inv tz).mp p))).mpr g,tz⟩

theorem hs_reorder_step (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (pick : ∀ z, B z ∨ ¬ B z)
    (real : ∀ {a}, am_star Q e o a a → ¬ B a)
    (inv : ∀ {a b}, ac_recip Q e o a b → (B a ↔ B b))
    (eq : ∀ x y z, U x y z ↔ hs_reorder B K x y z)
    (marks : ∀ x z, ConstantRow K x z ↔ SameRow Q x o ∧ SameRow Q e z)
    (half : ∀ x y, hs_half K x y ↔ IntrinsicSum Q x y o)
    (pair : ∀ H J, hs_guided K H J ↔ pmv_pair Q H J)
    (dual : ∀ x y z, hs_dual K x y z ↔ L x y z) :
    hs_same_tests K U ∧ (∀ x y z, hs_dual U x y z ↔ hs_reorder B L x y z) := by
  have off {z : X} (ez : SameRow Q e z) : ¬ B z :=
    real (am_star_move w am_star_one ez ez)
  have zero {z : X} (zo : SameRow Q z o) : ¬ B z :=
    real (am_star_move w am_star_zero (am_rev zo) (am_rev zo))
  have origin (x z) (g : K o x z) : ¬ B z := by
    have h := (marks o e).mpr ⟨am_refl,am_refl⟩ x
    rcases face with k|k
    · exact off (ac_compact_unique w ((k o x e).mp h) ((k o x z).mp g))
    exact off (ac_partner_unique w ((k o x e).mp h) ((k o x z).mp g))
  have same := hs_reorder_tests pick eq origin
    (fun x z c => ⟨off ((marks x z).mp c).2,zero ((marks x z).mp c).1⟩)
    (fun z h => zero ((an_fixed w ((half z z).mp h)).mp am_refl))
  have unit (i) : hs_unit K i ↔ SameRow Q e i :=
    ⟨fun ⟨x,h⟩ => ((marks x i).mp h).2,fun ei => ⟨o,(marks o i).mpr ⟨am_refl,ei⟩⟩⟩
  exact ⟨same,hs_reorder_dual w face pick eq inv
    (fun x y z => (dual x y z).symm.trans (hs_dual_cell w unit half pair))
    (fun _ _ _ => hs_same_dual_cell w same unit half pair)⟩

/-- This is a literal second application to the newly produced table.
    It does not assume equality of pointwise equivalent predicates. -/
theorem hs_reorder_return (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pick : ∀ z, B z ∨ ¬ B z)
    (real : ∀ {a}, am_star Q e o a a → ¬ B a)
    (inv : ∀ {a b}, ac_recip Q e o a b → (B a ↔ B b))
    (eq : ∀ x y z, U x y z ↔ hs_reorder B K x y z) :
    hs_same_tests K U ∧ hs_same_tests L (hs_dual U) ∧
      (∀ x y z, hs_dual U x y z ↔ hs_reorder B L x y z) ∧
      (∀ x y z, hs_dual (hs_dual U) x y z ↔ U x y z) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have neg := hs_group_opposite w first second
  have scale := hs_guided_iff w first second
  obtain ⟨k,l⟩ := hs_group_duality sol
  obtain ⟨c,step⟩ := hs_reorder_step w (.inl first) pick real inv eq
    (fun _ _ => (hs_constant_cells w first second).1) neg (fun H J => (scale H J).1) k
  obtain ⟨d,back⟩ := hs_reorder_step w (.inr second) pick real inv step
    (fun _ _ => (hs_constant_cells w first second).2)
    (fun x y => (hs_half_both sol x y).symm.trans (neg x y)) (fun H J => (scale H J).2) l
  exact ⟨c,d,step,fun x y z => (back x y z).trans (eq x y z).symm⟩

#print axioms hs_same_dual_cell
#print axioms hs_reorder_dual
#print axioms hs_reorder_step
#print axioms hs_reorder_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
