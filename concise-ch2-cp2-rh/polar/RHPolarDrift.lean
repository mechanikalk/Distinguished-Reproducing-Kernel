import RHPolarRate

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The rate per doubled parameter is determined without using a
    logarithm. The first summand is C/S = 1/rho. The last is
    T/C, equal to -rho on the compact face and rho on the ball. -/
theorem polar_drift (w : rw_marked Q e o f M D P)
    (cr : am_mul Q e o c r s) (rc : Aligned Q e r) (nr : ¬ SameRow Q r o)
    (nc : ¬ SameRow Q c o) (rt : Aligned Q e t)
    (sa : hs_sign Q o sign s x) (xt : IntrinsicSum Q x t o)
    (sy : hs_cube Q e o s y) (yc : am_mul Q e o y c z) :
    ∃ a b p q k h, am_mul Q e o a r e ∧ am_mul Q e o a s c ∧ am_mul Q e o b c t ∧
      (sign = true → IntrinsicSum Q r b o) ∧ (sign = false → SameRow Q b r) ∧
      IntrinsicSum Q a a p ∧ IntrinsicSum Q p a q ∧ IntrinsicSum Q q b k ∧
      IntrinsicSum Q h h k ∧ PolarRate Q e o s c t z h ∧
      ∀ l, PolarRate Q e o s c t z l ↔ SameRow Q l h := by
  obtain ⟨a,ar⟩ := ap_divide w rc am_unit nr
  have ac := ad_axis w cr
  have as' := contact_path w ar (aq_comm w cr rc) am_one_left
  obtain ⟨b,bc⟩ := ap_divide w ac rt nc
  have cb := aq_comm w bc ac
  have ns := fun h => ((am_zero w cr).mp h).elim nc nr
  have ny := fun h => ns ((hs_cube_zero w sy).mp h)
  have nz := fun h => ((am_zero w yc).mp h).elim ny nc
  have ra := ad_axis w ar
  obtain ⟨p,rp,aa,_⟩ := ah_sum w ra ra
  obtain ⟨q,rq,pa,_⟩ := ah_sum w rp ra
  obtain ⟨k,rk,qb,_⟩ := ah_sum w rq (ad_axis w bc)
  obtain ⟨h,_,hh,_⟩ := polar_half w rk
  obtain ⟨i,ss,si⟩ := sy
  have test := fun l => polar_rate_iff (h:=l) w ss si yc nz as' bc aa (an_swap w pa) qb
  refine ⟨a,b,p,q,k,h,ar,as',bc,?_,?_,aa,pa,qb,hh,(test h).mpr hh,?_⟩
  · rintro rfl
    obtain ⟨l,rb⟩ := (an_group w).reversible.toProbeSum.total r b
    obtain ⟨j,cj,_⟩ := am_total w ac l
    have st := ag_distrib w rb cr cb cj
    have jo := (an_group w).single ((ag_rows w sa am_refl am_refl).mp st) xt
    exact (ag_rows w am_refl am_refl ((am_zero w cj).mp jo |>.resolve_left nc)).mp rb
  · rintro rfl
    exact (am_cancel w nc cb cr).mpr (an_unique w xt (an_swap w sa))
  intro l
  exact (test l).trans ⟨fun ll => ri_half_unique w ll hh am_refl,
    fun lh => (ag_rows w lh lh am_refl).mpr hh⟩

#print axioms polar_drift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
