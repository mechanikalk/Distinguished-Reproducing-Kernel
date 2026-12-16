import SignedSurvivingTests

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

/-- On the unit column compare two shifted inputs, a = 1+x and
    b = 1+y = i*a. The proposed law is that the output turns by j. -/
def hs_turn_column (Q : X → X → Prop) (e o i j : X) (U : X → X → X → Prop) :=
  ∀ x a y b r s, Aligned Q e x → IntrinsicSum Q e x a → am_mul Q e o i a b →
    IntrinsicSum Q e y b → U x e r → U y e s → am_mul Q e o j r s

/-- Derive the turn law for the compact face from the product of cubes. -/
theorem hs_compact_turn (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ii : am_mul Q e o i i n) (ij : am_mul Q e o i n j) :
    hs_turn_column Q e o i j K := by
  intro x a y b r s rx ex ia ey xr ys
  have ra := an_sum_axis w am_unit rx ex
  have ry := az_diff_axis w am_unit (am_closed w ia ra) ey
  obtain ⟨d,aa,_⟩ := am_total w ra a
  obtain ⟨t,ad,_⟩ := am_total w ra d
  have ct : ac_compact Q e o x e t := ⟨x,ap_scalar w rx,a,d,ex,aa,ad⟩
  have tr := ac_compact_unique w ct ((first x e r).mp xr)
  have rj := am_closed w ij (am_closed w ii (ad_axis w ii))
  obtain ⟨v,jr,_⟩ := am_total w rj r
  obtain ⟨p,bb,bp⟩ := hs_cube_product w ⟨n,ii,ij⟩ ⟨d,aa,am_move w ad am_refl am_refl tr⟩ ia jr
  have cv : ac_compact Q e o y e v := ⟨y,ap_scalar w ry,b,p,ey,bb,bp⟩
  exact am_move w jr am_refl am_refl (ac_compact_unique w cv ((first y e s).mp ys))

/-- When the only possible error at a position is reversal, the turn
    law fixes its orientation. A second reversal would make i and j
    act alike on a nonzero output. Zero is handled separately. -/
theorem hs_turn_correct (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (star : am_star Q e o i j) (unit : am_mul Q e o i j e) (ne : ¬ SameRow Q i j)
    (std : hs_turn_column Q e o i j K)
    (pattern : hs_pattern Q K U) (alt : ∀ x z, U x e z → K x e z ∨ K e x z)
    (law : hs_turn_column Q e o i j U) (rx : Aligned Q e x) (xr : U x e r) : K x e r := by
  rcases alt x r xr with h|h
  · exact h
  have ri := am_star_axis w star
  have nj : ¬ SameRow Q j o := fun z => am_one_live w ((am_zero w unit).mpr (.inr z))
  obtain ⟨a,ra,ex,_⟩ := ah_sum w am_unit rx
  obtain ⟨b,ia,_⟩ := am_total w ri a
  obtain ⟨y,ey⟩ := (an_group w).reversible.onto e b
  obtain ⟨s,ys,_⟩ := pattern.1 y e
  have js := law _ _ _ _ _ _ rx ex ia ey xr ys
  obtain ⟨t,k,row⟩ := hs_output_rows w (.inl first) x e
  have tr := hs_output_star w (.inl first) k h
  rcases alt y s ys with p|p
  · have jt := std _ _ _ _ _ _ rx ex ia ey k p
    exact (row r).mpr ((am_cancel w nj jt js).mpr am_refl)
  rcases hs_row_cases w r o with ro|live
  · have to' := am_star_congr w (am_star_rev w tr) am_star_zero ro
    exact (row r).mpr (am_trans to' (am_rev ro))
  obtain ⟨u,yu,_⟩ := hs_output_rows w (.inl first) y e
  have us := hs_output_star w (.inl first) yu p
  obtain ⟨v,ir,_⟩ := am_total w ri r
  have ju := std _ _ _ _ _ _ rx ex ia ey k yu
  have uv := ac_star_product w (am_star_rev w star) tr ju ir
  have vs := am_star_congr w uv us am_refl
  have rr := am_star_axis w (am_star_rev w tr)
  exact (ne ((am_cancel w live (aq_comm w ir rr) (aq_comm w js rr)).mpr vs)).elim

/-- A single covariance equation on the scalar column is equivalent
    to validity in the indicated class. Each valid face in this class
    already has the equation. -/
theorem hs_turn_selects (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (star : am_star Q e o i j) (unit : am_mul Q e o i j e) (ne : ¬ SameRow Q i j)
    (std : hs_turn_column Q e o i j K) :
    ∀ V, hs_same_tests K V → hs_pattern Q K V →
        (∀ x z, V x e z → K x e z ∨ K e x z) →
        (hs_face V ↔ hs_turn_column Q e o i j V) := by
  intro V same pattern alt
  refine (hs_column_valid w first second same pattern).trans ?_
  constructor
  · intro col x a y b r s rx ex ia ey xr ys
    have ry := az_diff_axis w am_unit (am_closed w ia (an_sum_axis w am_unit rx ex)) ey
    exact std _ _ _ _ _ _ rx ex ia ey ((col x r rx).mpr xr) ((col y s ry).mpr ys)
  intro law x z rx
  obtain ⟨r,h,row⟩ := pattern.1 x e
  have k := hs_turn_correct w first star unit ne std pattern alt law rx h
  obtain ⟨a,_,fibre⟩ := hs_output_rows w (.inl first) x e
  have ar := (fibre r).mp k
  exact (fibre z).trans (Iff.trans ⟨am_trans (am_rev ar),am_trans ar⟩ (row z).symm)

#print axioms hs_turn_column
#print axioms hs_compact_turn
#print axioms hs_turn_correct
#print axioms hs_turn_selects
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
