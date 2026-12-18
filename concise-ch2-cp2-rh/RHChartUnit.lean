import RHDualStabilizer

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Matching just the raw origin diagonal tests whether the induced
    action on the whole chart preserves every cell on both faces. -/
theorem origin_test (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (R : (X × X) → (X × X) → Prop) :
    ((∃ y a, ChartPart Q e o R o y ∧ K o o a ∧ K y y a) ↔ ChartPart Q e o R o o) ∧
    ((∃ y b, ChartPart Q e o R o y ∧ L o o b ∧ L y y b) ↔ ChartPart Q e o R o o) := by
  have fixed {y : X} (h : ChartPart Q e o R o y)
      (same : (∃ a, K o o a ∧ K y y a) ∨ (∃ b, L o o b ∧ L y y b)) : ChartPart Q e o R o o :=
    chart_names w h ((ah_anisotropic w ((shell_orbit w k' l' (ap_zero w o)).1.mp same)).mp am_refl)
  obtain ⟨a,ka,_⟩ := (ac_total w o o).1
  obtain ⟨b,lb,_⟩ := (ac_total w o o).2
  have ko := (k' _ _ _).mpr ka
  have lo := (l' _ _ _).mpr lb
  constructor
  · exact ⟨fun ⟨_,_,h,i,j⟩ => fixed h (.inl ⟨_,i,j⟩),fun h => ⟨o,a,h,ko,ko⟩⟩
  exact ⟨fun ⟨_,_,h,i,j⟩ => fixed h (.inr ⟨_,i,j⟩),fun h => ⟨o,b,h,lo,lo⟩⟩

/-- A unit multiplier at the origin is sufficient. A constant phase
    across the chart and simultaneous preservation are conclusions. -/
theorem origin_unit (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R) :
    (∃ y i, ChartLift Q e o R o y i ∧ NormAt Q e o i e) ↔ ChartPart Q e o R o o := by
  constructor
  · rintro ⟨y,i,hit,unit⟩
    have yy := phase_pair w law unit hit hit (ap_zero w o)
    exact chart_names w ⟨i,hit⟩ ((ah_anisotropic w yy).mp am_refl)
  rintro ⟨i,h⟩
  exact ⟨o,i,h,(fixed_phase w law all h).1⟩

/-- A moving isometry of the ball is everywhere defined on the ball
    but must miss at least one point of the whole affine domain. -/
theorem moving_pole (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (h : ChartPart Q e o R o x) (nx : ¬ SameRow Q x o) :
    ∃ y U, R (e,y) U ∧ SameRow Q U.1 o ∧ ¬ ∃ v, ChartPart Q e o R y v := by
  obtain ⟨B,g⟩ := all (e,o) am_unit
  obtain ⟨A,ra,V,p,z,v⟩ := (hs_preserving_rigid w law all).1 (o,B.2) (am_null w)
  have nb : ¬ SameRow Q B.2 o := by
    obtain ⟨i,ni,C,s,t⟩ := h
    have eq := ((hs_preserving_rigid w law all).2.1 _ _ _ _ am_unit am_unit s g).mp ⟨am_refl,am_refl⟩
    exact fun zero => nx (((am_zero w t.2).mp (am_trans eq.2 zero)).resolve_left ni)
  have na : ¬ SameRow Q A.1 o := by
    intro zero
    have ao := (hs_zero w (carrier_read w sign ra A.2)).mp zero
    have hit : hs_pair Q e o sign o B.2 B.1 B.2 o :=
      hs_move w ((law p g o).mp ao) z v am_refl am_refl
    obtain ⟨_,_,_,_,_,op,diag,bc,pc⟩ := hit
    have p0 := (am_zero w op).mpr (.inl am_refl)
    have c0 := (an_group w).cancel ((ag_rows w p0 am_refl am_refl).mp pc)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 am_refl
    exact nb ((ah_anisotropic w diag).mp ((hs_sign_zero w bc).mp c0))
  obtain ⟨y,ay⟩ := divide_vector w ra na A.2
  obtain ⟨U,j⟩ := all (e,y) am_unit
  have t := (hs_preserving_rigid w law all).2.2.2 _ _ _ _ A.1 A.1 am_unit j p am_refl
    (show hs_smul Q e o A.1 (e,y) A from ⟨am_one_right w ra,ay⟩)
  have zero := ((am_zero w t.1).mp z).resolve_left na
  exact ⟨y,U,j,zero,fun hv => ((lift_iff w law all j).mp hv) zero⟩

#print axioms origin_test
#print axioms origin_unit
#print axioms moving_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
