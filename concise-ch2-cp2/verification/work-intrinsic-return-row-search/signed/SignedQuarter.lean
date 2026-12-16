import SignedCenter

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

/-- The two tests in TableSelected have different roles. Centrality
    gives one scalar on the entire plane. The period and its moved
    witness force the square of this scalar to be the opposite unit. -/
theorem hs_selected_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (en : IntrinsicSum Q e n o) (R : X → X → Prop) :
    TableSelected K R ↔ ∃ k, am_mul Q e o k k n ∧
      ∀ x y, R x y ↔ am_mul Q e o k x y := by
  constructor
  · rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
    obtain ⟨k,m,km,_,graph⟩ := (hs_center_iff w first second R).mp ⟨g,c⟩
    have rk := am_star_axis w km
    obtain ⟨a,kk,_⟩ := am_total w rk k
    obtain ⟨u,au⟩ := g.total a
    obtain ⟨v,uv⟩ := g.total u
    have ek := (graph e k).mpr (am_one_right w rk)
    have ka := (graph k a).mpr kk
    have ve := (hs_point_rows w first second v e).2.mpr (four e k a u v ek ka au uv)
    have aa := am_compose w kk ((graph a u).mp au) ((graph u v).mp uv)
    rcases an_order_two w (am_move w aa am_refl am_refl ve) with ea|neg
    · have ax := am_compose w kk ((graph x y).mp xy) ((graph y z).mp yz)
      have zx := am_congr w ax am_one_left (am_rev ea) am_refl
      exact (ne ((hs_point_rows w first second z x).2.mp zx)).elim
    exact ⟨k,am_move w kk am_refl am_refl (an_unique w neg en),graph⟩
  rintro ⟨k,kk,graph⟩
  obtain ⟨m,_,km,_⟩ := am_star_total w (ad_axis w kk)
  have unit := an_square_inverse w en kk (an_skew w en kk km)
  obtain ⟨g,c⟩ := hs_phase_central w first second km unit graph
  refine ⟨g,c,?_,e,k,n,(graph e k).mpr (am_one_right w (ad_axis w kk)),
    (graph k n).mpr kk,fun h => an_distinct w en (am_rev ((hs_point_rows w first second n e).2.mpr h))⟩
  intro x y z u v xy yz zu uv
  have xv := (an_exact w en kk ((graph x y).mp xy) ((graph y z).mp yz)
    ((graph z u).mp zu) ((graph u v).mp uv)).1
  exact (hs_point_rows w first second v x).2.mp (am_rev xv)

/-- Exactly two central quarter-turns, up to pointwise equivalence.
    Their images of the unit are distinct, opposite and adjoint. -/
theorem hs_two_turns (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ i j, ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧ am_star Q e o i j ∧
      am_mul Q e o i j e ∧ ∀ R, TableSelected K R ↔
        (∀ x y, R x y ↔ am_mul Q e o i x y) ∨ (∀ x y, R x y ↔ am_mul Q e o j x y) := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,unit,_,ne,adj,ij,_⟩ := an_quarter w en
  obtain ⟨_,jj,_⟩ := am_total w (am_star_axis w (am_star_rev w adj)) j
  have eq := am_star_congr w (ac_star_product w adj adj ii jj) (an_self w en) am_refl
  have sq := am_move w jj am_refl am_refl eq
  refine ⟨i,j,ne,ij,adj,unit,?_⟩
  intro R
  refine (hs_selected_iff w first second en R).trans ?_
  constructor
  · rintro ⟨k,kk,h⟩
    have move {a : X} (ka : SameRow Q k a) (x y : X) : R x y ↔ am_mul Q e o a x y :=
      (h x y).trans ⟨fun t => am_move w t ka am_refl am_refl,
        fun t => am_move w t (am_rev ka) am_refl am_refl⟩
    rcases rr_square_split w ii kk with r|s
    · exact .inl (move (am_rev r))
    exact .inr (move (an_unique w s ij))
  rintro (h|h)
  · exact ⟨i,ii,h⟩
  exact ⟨j,sq,h⟩

theorem hs_turn_square (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : TableSelected K R) (x y : X) : Chain R R x y ↔ IntrinsicSum Q x y o := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨k,kk,graph⟩ := (hs_selected_iff w first second en R).mp h
  constructor
  · rintro ⟨u,xu,uy⟩
    exact an_twice w en kk ((graph x u).mp xu) ((graph u y).mp uy)
  intro xy
  obtain ⟨u,xu⟩ := h.1.total x
  obtain ⟨v,uv⟩ := h.1.total u
  have xv := an_twice w en kk ((graph x u).mp xu) ((graph u v).mp uv)
  exact ⟨u,xu,(graph u y).mpr (am_move w ((graph u v).mp uv) am_refl am_refl (an_unique w xv xy))⟩

/-- No origin, sign, scalar operations or additional table are
    arguments to the half-turn test. -/
def hs_half (K : X → X → X → Prop) (x y : X) :=
  ∃ R, TableSelected K R ∧ Chain R R x y

theorem hs_group_opposite (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    hs_half K x y ↔ IntrinsicSum Q x y o := by
  constructor
  · rintro ⟨R,h,t⟩
    exact (hs_turn_square w first second h x y).mp t
  intro xy
  obtain ⟨i,_,_,_,_,_,turns⟩ := hs_two_turns w first second
  have h := (turns (am_mul Q e o i)).mpr (.inl (fun _ _ => Iff.rfl))
  exact ⟨_,h,(hs_turn_square w first second h x y).mpr xy⟩

theorem hs_half_both (sol : rax_solution Q e K L) (x y : X) :
    hs_half K x y ↔ hs_half L x y :=
  ⟨fun ⟨R,g,t⟩ => ⟨R,(hs_selected_both sol R).mp g,t⟩,
    fun ⟨R,g,t⟩ => ⟨R,(hs_selected_both sol R).mpr g,t⟩⟩

#print axioms hs_selected_iff
#print axioms hs_two_turns
#print axioms hs_turn_square
#print axioms hs_half
#print axioms hs_group_opposite
#print axioms hs_half_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
