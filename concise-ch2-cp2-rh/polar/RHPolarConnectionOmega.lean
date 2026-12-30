import RHPolarConnectionExterior
import RHLattice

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

variable {sign : Bool}

/-- Evaluate the Kähler form on real directions u,j. The multiplication
    by a quarter-turn follows the alternating difference of g. -/
def PolarConnectionOmega (Q : X → X → Prop) (e o : X) (sign : Bool) (x u j i y : X) :=
  ∃ a b t, Turn Q e o i ∧ TangentPair Q e o sign x x u j a ∧
    TangentPair Q e o sign x x j u b ∧ IntrinsicSum Q b t a ∧ am_mul Q e o i t y

theorem polar_connection_omega_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d) (u j : X)
    (hi : Turn Q e o i) :
    ∃ y v, PolarConnectionOmega Q e o sign x u j i y ∧ am_mul Q e o i y v := by
  obtain ⟨a,gu⟩ := tangent_total w base pd.2 u j
  obtain ⟨b,gj⟩ := tangent_total w base pd.2 j u
  obtain ⟨t,bt⟩ := (an_group w).reversible.onto b a
  obtain ⟨y,it⟩ := am_total w (turn_axis w hi) t
  obtain ⟨v,iy⟩ := am_total w (turn_axis w hi) y
  exact ⟨y,v,⟨a,b,t,hi,gu,gj,bt,it.1⟩,iy.1⟩

/-- On either face and for every quarter-turn, F = ε i ω. -/
theorem polar_connection_curvature (w : rw_marked Q e o f M D P)
    (curv : PolarConnectionCurvature Q e o sign x u j z)
    (omega : PolarConnectionOmega Q e o sign x u j i y) (iy : am_mul Q e o i y v) :
    hs_sign Q o sign v z := by
  obtain ⟨a,b,t,⟨_,en,ii⟩,gu,gj,bt,it⟩ := omega
  have tv := ad_right w (an_group w) en am_one_left (am_compose w ii it iy) am_zero_left
  have av := ro_back w bt tv
  obtain ⟨_,ac⟩ := hs_sign_total w sign a
  obtain ⟨_,bd⟩ := hs_sign_total w sign b
  have sum := polar_connection_exterior w curv gu gj ac bd
  obtain ⟨_,vs⟩ := hs_sign_total w sign v
  have eq := (an_group w).cancel ((trace_sign_sum w ac vs av).mpr bd) sum am_refl
  exact hs_sign_scale w vs am_one_left (am_move w am_one_left am_refl am_refl eq)

theorem polar_connection_curvature_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (h : PolarConnectionCurvature Q e o sign x u j p)
    (g : PolarConnectionCurvature Q e o sign x u j q) : p = q := by
  obtain ⟨a,gu⟩ := tangent_total w base pd.2 u j
  obtain ⟨b,gj⟩ := tangent_total w base pd.2 j u
  obtain ⟨_,ac⟩ := hs_sign_total w sign a
  obtain ⟨_,bd⟩ := hs_sign_total w sign b
  have hp := polar_connection_exterior w h gu gj ac bd
  have hq := polar_connection_exterior w g gu gj ac bd
  have rq := az_diff_axis w (hs_sign_axis w (tangent_axis w gu) ac)
    (hs_sign_axis w (tangent_axis w gj) bd) hq
  exact pin (rw_exact pin rq) ((an_group w).cancel hp hq am_refl)

#print axioms PolarConnectionOmega
#print axioms polar_connection_omega_total
#print axioms polar_connection_curvature
#print axioms polar_connection_curvature_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
