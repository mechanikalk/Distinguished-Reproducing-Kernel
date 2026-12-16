import ReturnOrderNorm

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
variable {q r s : X}

/-- Every pair of squares in the fixed part adding to one occurs as
    the spread and projection fraction of a unit row against e. -/
theorem rm_realize (w : rw_marked Q e o f M D P) (sq : ro_real_square Q e o q)
    (st : ro_real_square Q e o t) (qt : IntrinsicSum Q q t e) :
    ∃ z, ap_value Q e o z z e ∧ aq_read Q e o z e q t := by
  obtain ⟨a,sa,aa⟩ := st
  obtain ⟨b,sb,bb⟩ := sq
  obtain ⟨v,bf,_⟩ := am_total w (am_star_axis w sb) f
  obtain ⟨z,h⟩ := (an_group w).reversible.total a v
  have zz := ap_formula w h bf h bf sa sb aa bb (an_swap w qt)
  have ze := (ap_coordinates w h bf (am_star_axis w sa)).1
  exact ⟨z,zz,e,e,a,a,e,t,zz,ap_scalar w am_unit,ze,ap_swap w ze sa,
    am_one_left,aa,am_one_live w,qt,am_one_right w (am_closed w aa (am_star_axis w sa))⟩

/-- An orthogonal decomposition gives two fractions of the same
    nonzero self-pairing. This avoids subtracting squares. -/
theorem rm_bounds (w : rw_marked Q e o f M D P)
    (p : aq_read Q e o x y q t) : ro_real_square Q e o q ∧ ro_real_square Q e o t := by
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨_,_,_,_,_,_,_,_,_,_,uu,vv,_,ti,qj⟩ := aq_projection w p xx
  have nx := ((aq_range w).mp ⟨q,t,p⟩).1
  have na : ¬ SameRow Q a o := fun h => nx (aq_null w (ap_compat w xx am_refl am_refl h))
  exact ⟨ro_quot w (ro_diag w xx) (ro_diag w vv) na qj,ro_quot w (ro_diag w xx) (ro_diag w uu) na ti⟩

/-- A strictly smaller projection fraction corresponds to a nonzero
    orthogonal residual. A strictly smaller spread corresponds to a
    nonzero projection. -/
theorem rm_endpoints (w : rw_marked Q e o f M D P)
    (p : aq_read Q e o x y q t) :
    (ro_less Q e o q e ↔ ¬ ap_value Q e o x y o) ∧
    (ro_less Q e o t e ↔ ¬ Aligned Q x y) := by
  obtain ⟨sq,st⟩ := rm_bounds w p
  obtain ⟨qt,_,_,toZ,_⟩ := aq_laws w p
  constructor <;> constructor
  · rintro ⟨j,⟨_,nj⟩,qj⟩ h
    exact nj (am_trans ((an_group w).cancel qj qt am_refl) (toZ.mpr h))
  · exact fun h => ⟨t,⟨st,fun r => h (toZ.mp r)⟩,qt⟩
  · rintro ⟨j,⟨_,nj⟩,tj⟩ h
    exact nj (am_trans ((an_group w).cancel tj (an_swap w qt) am_refl) ((aq_zero w p).mpr h))
  · exact fun h => ⟨q,⟨sq,fun r => h ((aq_zero w p).mp r)⟩,an_swap w qt⟩

/-- A zero product of the two self-pairings forces a zero cross
    product and aligned inputs. This case needs no division. -/
theorem rm_null (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (ab : am_mul Q e o a b r) (cd : am_mul Q e o c d s) (hr : SameRow Q r o) :
    SameRow Q s o ∧ Aligned Q x y := by
  rcases (am_zero w ab).mp hr with ha|hb
  · have hx := (ah_anisotropic w xx).mp ha
    have hd := ap_unique w yx (ap_null w ((am_is_zero w).mpr hx) y)
    exact ⟨(am_zero w cd).mpr (.inr hd),
      total_aligned_flip (am_along (rw_align (zero_axis (ra_origin w))) (am_rev hx))⟩
  have hy := (ah_anisotropic w yy).mp hb
  have hc := ap_unique w xy (ap_null w ((am_is_zero w).mpr hy) x)
  exact ⟨(am_zero w cd).mpr (.inl hc),
    am_along (rw_align (zero_axis (ra_origin w))) (am_rev hy)⟩

/-- Translate the square gap into both equality and strict comparison. -/
theorem rm_compare (w : rw_marked Q e o f M D P)
    (sj : IntrinsicSum Q s j r) (sq : ro_real_square Q e o j) :
    (SameRow Q s r ↔ SameRow Q j o) ∧ (ro_less Q e o s r ↔ ¬ SameRow Q j o) := by
  have g := an_group w
  have so := (g.reversible.zero (ra_origin w) s).2
  refine ⟨⟨fun h => g.cancel sj so (am_rev h),
    fun h => g.single so ((ag_rows w am_refl h am_refl).mp sj)⟩,?_,
    fun h => ⟨j,⟨sq,h⟩,sj⟩⟩
  rintro ⟨u,⟨_,nu⟩,su⟩ h
  exact nu (am_trans (g.cancel su sj am_refl) h)

/-- Cauchy-Schwarz, including zero vectors. The difference is a
    square in the fixed part and vanishes exactly at alignment. -/
theorem rm_cauchy (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (xy : ap_value Q e o x y c) (yx : ap_value Q e o y x d)
    (ab : am_mul Q e o a b r) (cd : am_mul Q e o c d s) :
    (∃ j, ro_real_square Q e o j ∧ IntrinsicSum Q s j r) ∧
      (SameRow Q s r ↔ Aligned Q x y) ∧ (ro_less Q e o s r ↔ ¬ Aligned Q x y) := by
  have gap : ∃ j, ro_real_square Q e o j ∧ IntrinsicSum Q s j r ∧
      (SameRow Q j o ↔ Aligned Q x y) := by
    rcases ag_classify w r with hr|⟨k,rk⟩
    · have rz := (am_is_zero w).mp hr
      obtain ⟨sz,al⟩ := rm_null w xx yy xy yx ab cd rz
      have so := ((an_group w).reversible.zero (ra_origin w) s).2
      exact ⟨o,⟨o,am_star_zero,am_zero_left⟩,
        (ag_rows w am_refl am_refl (am_trans sz (am_rev rz))).mp so,
        fun _ => al, fun _ => am_refl⟩
    have nr : ¬ SameRow Q r o := fun h => ra_origin w k ((h k).mp rk)
    obtain ⟨q,t,p,_⟩ := (aq_domain w xx yy).mp
      ⟨fun h => nr ((am_zero w ab).mpr (.inl h)),
        fun h => nr ((am_zero w ab).mpr (.inr h))⟩
    obtain ⟨_,j,qr,js⟩ := (aq_spread w xx yy xy yx ab cd).mp ⟨t,p⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,vv,_,_,qv⟩ := aq_projection w p xx
    have m := am_compose w qv ab qr
    exact ⟨j,ro_product w (ro_diag w vv) (ro_diag w yy) m,an_swap w js,
      fun h => (aq_zero w p).mp (((am_zero w qr).mp h).resolve_right nr),
      fun h => (am_zero w qr).mpr (.inl ((aq_zero w p).mpr h))⟩
  obtain ⟨j,sq,sj,h⟩ := gap
  obtain ⟨eq,lt⟩ := rm_compare w sj sq
  exact ⟨⟨j,sq,sj⟩,eq.trans h,lt.trans (not_congr h)⟩

theorem rm_range (w : rw_marked Q e o f M D P) :
    (∃ x y, aq_read Q e o x y q t) ↔
      ro_real_square Q e o q ∧ ro_real_square Q e o t ∧ IntrinsicSum Q q t e := by
  constructor
  · rintro ⟨x,y,p⟩
    obtain ⟨sq,st⟩ := rm_bounds w p
    exact ⟨sq,st,(aq_laws w p).1⟩
  rintro ⟨sq,st,qt⟩
  obtain ⟨x,_,p⟩ := rm_realize w sq st qt
  exact ⟨x,e,p⟩

#print axioms rm_realize
#print axioms rm_bounds
#print axioms rm_endpoints
#print axioms rm_null
#print axioms rm_compare
#print axioms rm_cauchy
#print axioms rm_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
