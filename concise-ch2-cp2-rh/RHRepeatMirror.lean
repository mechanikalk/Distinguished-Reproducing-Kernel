import RHRepeatLabels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


theorem repeat_reciprocal (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) (ax : ac_recip Q e o a x) (by' : ac_recip Q e o b y) :
    am_star Q e o x y := by
  rcases ax with ⟨ao,xo⟩|ax
  · have bo := am_star_congr w ab am_star_zero ao
    exact .inl ⟨xo,(ac_recip_zero w by').mpr bo⟩
  rcases by' with ⟨bo,yo⟩|by'
  · have ao := am_star_congr w (am_star_rev w ab) am_star_zero bo
    exact .inl ⟨(ac_recip_zero w (.inr ax)).mpr ao,yo⟩
  exact inverse_adjoint w ab ax by'

/-- Reversing a cell gives the adjoint, on either face. -/
theorem repeat_mirror (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : (K x y u ∧ K y x v) ∨ (L x y u ∧ L y x v)) :
    am_star Q e o u v := by
  rcases pair with ⟨xy,yx⟩|⟨xy,yx⟩
  · obtain ⟨a,h,au⟩ := (hs_compact w).mp ((k' _ _ _).mp xy)
    obtain ⟨b,g,bv⟩ := (hs_compact w).mp ((k' _ _ _).mp yx)
    exact cube_adjoint w (hs_adjoint w h g) au bv
  obtain ⟨a,c,h,ac,cu⟩ := (hs_partner w).mp ((l' _ _ _).mp xy)
  obtain ⟨b,d,g,bd,dv⟩ := (hs_partner w).mp ((l' _ _ _).mp yx)
  exact repeat_reciprocal w (cube_adjoint w (hs_adjoint w h g) ac bd) cu dv

#print axioms repeat_reciprocal
#print axioms repeat_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
