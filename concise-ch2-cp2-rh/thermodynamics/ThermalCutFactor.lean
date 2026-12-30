import ThermalStepAtDiagonal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At any two ordered points, the quotient of the actual diagonals
    is a diagonal on a nonzero shell. The representatives of both
    endpoints stay fixed throughout. -/
theorem thermal_cut_factor (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x r) (yy : ap_value Q e o y y s)
    (rs : ro_less Q e o r s) (xd : K x x d) (yi : K y y i) :
    ∃ u j, ¬ SameRow Q u o ∧ K u u j ∧ am_mul Q e o d j i := by
  obtain ⟨h,_,_,_,rx,hh,hc,_⟩ := thermal_probe w k' l' xd
  obtain ⟨H,_,_,_,ry,HH,HC,_⟩ := thermal_probe w k' l' yi
  have er := (shell_equations (m:=o) w xx).1.mp rx.1
  have es := (shell_equations (m:=o) w yy).1.mp ry.1
  have ph := compact_positive w rx.1
  obtain ⟨k,_,hk,_⟩ := thermal_divide w ph (compact_positive w ry.1)
  obtain ⟨m,pm,em⟩ := (ro_dilate w ph (am_one_right w (ad_axis w hk)) hk).mpr
    ((thermal_translate w er es).mp rs)
  obtain ⟨u,hu⟩ := (shell_compact_range w).mpr ⟨m,em,pm.1⟩
  obtain ⟨g,uu,_⟩ := ap_total w u u
  have eg := (shell_equations (m:=o) w uu).1.mp hu
  have nu : ¬ SameRow Q u o := fun uo =>
    pm.2 (am_trans ((an_group w).cancel em eg am_refl) ((ah_anisotropic w uu).mpr uo))
  obtain ⟨j,uj,_⟩ := (compact_entries w k').2.2 u
  obtain ⟨_,_,_,_,ru,kk,kc,_⟩ := thermal_probe w k' l' uj
  have product := am_move w hk am_refl (hs_unique w hu ru.1) am_refl
  have square := aq_quad w product product hh kk HH
  exact ⟨u,j,nu,uj,aq_quad w product square hc kc HC⟩

/-- A factorization between specified diagonals identifies every
    realization on the same starting shell. -/
theorem thermal_factor_label (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (xd : K x x d) (ui : K u u i) (di : am_mul Q e o d i j)
    (xa : K x x a) (ub : K u u b) (ab : am_mul Q e o a b c) :
    SameRow Q j c := by
  have single := (compact_entries w k').2.1
  exact am_congr w di ab (single _ _ _ _ xd xa) (single _ _ _ _ ui ub)

#print axioms thermal_cut_factor
#print axioms thermal_factor_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
