import RHShellRadius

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
variable {e o f a b c d h i j m q r t u x y : X}

/-- Read the output d as a point of the same relation. Its squared
    norm exceeds the input squared norm by at least one unit.
    Equality in that bound occurs exactly at the origin. -/
theorem thermal_radius_step (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) (er : IntrinsicSum Q e r h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d) :
    ∃ s g, ap_value Q e o d d s ∧ ro_less Q e o r s ∧
      IntrinsicSum Q h g s ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ SameRow Q x o) := by
  have nr := ro_diag w xx
  have ph := ro_rise w nr (ro_unit w) (an_swap w er)
  have pd := ro_times w ph (ro_times w ph ph hh) hc
  have one : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  obtain ⟨a,ea,na,az⟩ := product_loss w (ro_unit w).1 ph am_one_left hh er er nr nr (fun z => z)
  obtain ⟨b,eb,nb,bz⟩ := cube_loss w (ro_unit w).1 ph one ⟨c,hh,hc⟩ er nr
  have rh := ad_axis w hh
  obtain ⟨p,ha,_⟩ := am_total w rh a
  have hp := ag_distrib w ea (am_one_right w rh) ha hc
  have np := ro_product w ph.1 na ha
  have pz : SameRow Q p o ↔ SameRow Q r o :=
    ⟨fun z => az.mp (((am_zero w ha).mp z).resolve_left ph.2),
     fun z => (am_zero w ha).mpr (.inr (az.mpr z))⟩
  obtain ⟨s,dd,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  have pair := norm_pair_axis w (p:=d) ⟨d,ro_self w pd.1,dd⟩
  obtain ⟨g,hg,ng,gz⟩ := product_loss w ph.1 pd (am_one_right w rh) dd hp eb np nb
    (fun z => bz.mpr (pz.mp z))
  obtain ⟨v,eg⟩ := (an_group w).reversible.toProbeSum.total e g
  have pv := ro_rise w ng (ro_unit w) (an_swap w eg)
  exact ⟨s,g,pair,⟨v,pv,az_rotate w (an_swap w er) eg hg⟩,
    hg,ng,gz.trans (pz.trans (ah_anisotropic w xx))⟩

/-- Finite nonempty unions of rows have a largest attained squared
    radius. The representatives of a row need not have equal names. -/
theorem thermal_peak (w : rw_marked Q e o f M D P) (S : X → Prop)
    (finite : ∀ F : (X → Prop) → Prop, (∀ a, F (SameRow Q a)) →
      (∀ U a, F U → F (fun y => U y ∨ SameRow Q a y)) →
      (∀ U V, F U → (∀ y, U y ↔ V y) → F V) → F S) :
    ∃ x r, S x ∧ ap_value Q e o x x r ∧
      ∀ y s, S y → ap_value Q e o y y s → ¬ ro_less Q e o r s := by
  let peak := fun U : X → Prop => ∃ x r, U x ∧ ap_value Q e o x x r ∧
      ∀ y s, U y → ap_value Q e o y y s → ¬ ro_less Q e o r s
  refine finite peak ?_ ?_ ?_
  · intro a
    obtain ⟨p,aa,_⟩ := ap_total w a a
    refine ⟨a,p,am_refl,aa,?_⟩
    intro y s ay yy gt
    exact ro_strict w gt (ap_unique w (ap_compat w aa ay ay am_refl) yy)
  · rintro U a ⟨x,r,ux,xx,top⟩
    obtain ⟨p,aa,_⟩ := ap_total w a a
    have keep : ¬ ro_less Q e o r p → peak (fun y => U y ∨ SameRow Q a y) := by
      intro no
      refine ⟨x,r,.inl ux,xx,?_⟩
      rintro y s (uy|ay) yy gt
      · exact top y s uy yy gt
      exact no (ro_lt_rows w gt am_refl (ap_unique w yy (ap_compat w aa ay ay am_refl)))
    rcases ro_total w (ro_self w (ro_diag w xx)) (ro_self w (ro_diag w aa)) with eq|up|down
    · exact keep (fun gt => ro_strict w gt eq)
    · refine ⟨a,p,.inr am_refl,aa,?_⟩
      rintro y s (uy|ay) yy gt
      · exact top y s uy yy (ro_trans w up gt)
      exact ro_strict w gt (ap_unique w (ap_compat w aa ay ay am_refl) yy)
    exact keep (ro_reverse w down)
  rintro U V ⟨x,r,ux,xx,top⟩ same
  exact ⟨x,r,(same x).mp ux,xx,fun y s vy => top y s ((same y).mpr vy)⟩

/-- A largest-radius row produces a new row. This concerns the actual
    diagonal of the selected table, with no transition law on states. -/
theorem thermal_escape (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (S : X → Prop)
    (finite : ∀ F : (X → Prop) → Prop, (∀ a, F (SameRow Q a)) →
      (∀ U a, F U → F (fun y => U y ∨ SameRow Q a y)) →
      (∀ U V, F U → (∀ y, U y ↔ V y) → F V) → F S) :
    ∃ x d, S x ∧ K x x d ∧ ∀ y, S y → ¬ SameRow Q d y := by
  obtain ⟨x,r,sx,xx,top⟩ := thermal_peak w S finite
  obtain ⟨h,plus⟩ := hs_total w true am_unit am_unit x x
  have er := (shell_equations (m:=o) w xx).1.mp plus
  obtain ⟨d,cube,_⟩ := denominator_cube w (hs_axis w plus)
  have hit := (k' _ _ _).mpr ((hs_compact w).mpr ⟨h,plus,cube⟩)
  obtain ⟨_,hh,hc⟩ := cube
  obtain ⟨s,_,dd,gt,_⟩ := thermal_radius_step w xx er hh hc
  exact ⟨x,d,sx,hit,fun y sy dy => top y s sy (ap_compat w dd dy dy am_refl) gt⟩

#print axioms thermal_radius_step
#print axioms thermal_peak
#print axioms thermal_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
