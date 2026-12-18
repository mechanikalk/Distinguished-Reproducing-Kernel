import RHCurvatureWeight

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Compare one column with its value at the common origin. -/
def RicciMatch (Q : X → X → Prop) (e o f : X) (sign : Bool) (x y p u j : X) :=
  ∃ s, RicciTensor Q e o f sign x y u j s ∧ RicciTensor Q e o f sign o o p j s

theorem response_origin (w : rw_marked Q e o f M D P) (sign : Bool) (p : X) :
    FirstResponse Q e o sign o o p p := by
  obtain ⟨a,h⟩ := signed_total w sign o p
  have po := ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).2
  have base := (radial_origin w sign o).1
  exact (response_iff w).mpr ⟨fun g => am_one_live w (hs_unique w base g),
    e,p,base,⟨a,o,h,am_zero_right w (signed_axis w h),po⟩,am_one_left⟩

theorem ricci_factor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e a)
    (three : IntrinsicSum Q a e b) (h : TangentPair Q e o sign x y u j c)
    (bc : am_mul Q e o b c d) :
    RicciTensor Q e o f sign x y u j s ↔ hs_sign Q o sign d s := by
  obtain ⟨_,ac,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) c
  exact ricci_tensor w h (ad_right w (an_group w) two am_one_left am_one_left ac)
    (ad_right w (an_group w) three ac am_one_left bc)

/-- The common factor cancels on rows without a supplied inverse. -/
theorem ricci_match (w : rw_marked Q e o f M D P)
    (gu : FirstResponse Q e o sign x y u q) (qj : ap_value Q e o q j a) :
    RicciMatch Q e o f sign x y p u j ↔ ap_value Q e o p j a := by
  have read : TangentPair Q e o sign x y u j a := ⟨q,gu,qj⟩
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,two⟩ := total e e
  obtain ⟨k,three⟩ := total i e
  have rk := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have nk := (ro_rise w (ro_rise w (ro_unit w).1 (ro_unit w) two).1 (ro_unit w) three).2
  obtain ⟨d,ka,_⟩ := am_total w rk a
  have origin {m : X} (g : ap_value Q e o p j m) :
      TangentPair Q e o sign o o p j m := ⟨p,response_origin w sign p,g⟩
  constructor
  · rintro ⟨s,h,g⟩
    obtain ⟨b,pj,_⟩ := ap_total w p j
    obtain ⟨_,kb,_⟩ := am_total w rk b
    have bd := (ricci_factor w two three (origin pj) kb).mp g
    have ad := (ricci_factor w two three read ka).mp h
    have eq := hs_sign_unique w (hs_reverse_sign w bd) (hs_reverse_sign w ad) am_refl
    exact ap_compat w pj am_refl am_refl ((am_cancel w nk kb ka).mpr eq)
  intro h
  obtain ⟨s,ds⟩ := hs_sign_total w sign d
  exact ⟨s,(ricci_factor w two three read ka).mpr ds,
    (ricci_factor w two three (origin h) ka).mpr ds⟩

/-- Only two probes are needed. -/
theorem ricci_columns (w : rw_marked Q e o f M D P) :
    (RicciMatch Q e o f sign x y p u e ∧ RicciMatch Q e o f sign x y p u f) ↔
      FirstResponse Q e o sign x y u p := by
  constructor
  · rintro ⟨he,hf⟩
    have regular := he
    obtain ⟨_,h,_⟩ := regular
    obtain ⟨q,g,_⟩ := (ricci_contract w).mp h
    obtain ⟨i,qe,_⟩ := ap_total w q e
    obtain ⟨j,qf,_⟩ := ap_total w q f
    have pe := (ricci_match w g qe).mp he
    have pf := (ricci_match w g qf).mp hf
    have eo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
    have basis : PlaneFrame Q e o e e f :=
      ⟨am_one_live w,ap_scalar w am_unit,trace_basis w,(ap_coordinates w eo am_zero_left am_unit).2⟩
    have qp := frame_separates w basis qe pe qf pf
    obtain ⟨live,d,z,base,⟨a,b,⟨c,qy,ca⟩,ax,sum⟩,dz⟩ := (response_iff w).mp g
    exact (response_iff w).mpr ⟨live,d,z,base,⟨a,b,⟨c,ap_compat w qy qp am_refl am_refl,ca⟩,ax,
      (ag_rows w qp am_refl am_refl).mp sum⟩,dz⟩
  intro h
  obtain ⟨_,pe,_⟩ := ap_total w p e
  obtain ⟨_,pf,_⟩ := ap_total w p f
  exact ⟨(ricci_match w h pe).mpr pe,(ricci_match w h pf).mpr pf⟩

/-- If the trace at e is absent use the zero column. The test needs
    neither a value of D nor a specified kernel or determinant. -/
def RicciBack (Q : X → X → Prop) (e o f : X) (sign : Bool) (x y p u : X) :=
  (RicciMatch Q e o f sign x y p u e ∧ RicciMatch Q e o f sign x y p u f) ∨
    ((¬ ∃ s, RicciTensor Q e o f sign x y e e s) ∧ SameRow Q u o)

theorem ricci_back (w : rw_marked Q e o f M D P) :
    RicciBack Q e o f sign x y p u ↔ ChartBack Q e o sign x y p u := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  constructor
  · rintro (reg|⟨missing,zero⟩)
    · exact ((response_iff w).mp ((ricci_columns w).mp reg)).2
    rcases ro_cases w d with z|nd
    · obtain ⟨t,h⟩ := tilt_total w sign x y p
      exact ⟨d,t,base,h,am_move w am_zero_left (am_rev z) am_refl (am_rev zero)⟩
    obtain ⟨s,r⟩ := ricci_total w base nd e e
    exact False.elim (missing ⟨s,(ricci_contract w).mpr r⟩)
  intro back
  rcases ro_cases w d with z|nd
  · refine .inr ⟨?_,?_⟩
    · rintro ⟨_,r⟩
      obtain ⟨_,g,_⟩ := (ricci_contract w).mp r
      exact ((response_iff w).mp g).1 ((hs_zero w base).mp z)
    obtain ⟨_,_,other,_,prod⟩ := back
    exact (am_zero w prod).mpr (.inl (am_trans (hs_unique w other base) z))
  exact .inl ((ricci_columns w).mpr ((response_iff w).mpr
    ⟨fun h => nd (hs_unique w base h),back⟩))

#print axioms RicciMatch
#print axioms response_origin
#print axioms ricci_factor
#print axioms ricci_match
#print axioms ricci_columns
#print axioms RicciBack
#print axioms ricci_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
