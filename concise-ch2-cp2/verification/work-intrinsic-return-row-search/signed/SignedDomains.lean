import SignedDependence
import SignedReturn
import ReturnOrderBall

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- The recovered cone is pointed. A compact homogeneous null vector
    has zero leading coordinate and zero plane component. -/
theorem hs_anisotropic (w : rw_marked Q e o f M D P) :
    hs_pair Q e o true a x a x o ↔ SameRow Q a o ∧ SameRow Q x o := by
  constructor
  · rintro ⟨_,_,_,_,ai,prod,xx,vt,sum⟩
    have pos := ro_transport w (ro_diag w xx) vt
    have z := ro_proper w (rr_norm w ai prod) pos sum
    have ao := ((am_zero w prod).mp z.1).elim id (aq_star_zero w ai).mp
    exact ⟨ao,(ah_anisotropic w xx).mp (am_trans vt z.2)⟩
  rintro ⟨ao,xo⟩
  have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact ⟨o,o,o,o,.inl ⟨ao,am_refl⟩,.inl ⟨ao,am_refl⟩,
    ap_compat w (ap_zero w x) (am_rev xo) am_refl am_refl,am_refl,z⟩

theorem hp_compact_null (w : rw_marked Q e o f M D P) (xa : hp_coords Q e o f A x) :
    hs_pair Q e o true A.1 x A.1 x o ↔ hp_same Q A (o,o,o) := by
  obtain ⟨h,_,bf,sum⟩ := xa
  have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have eq := av_same w sum bf h.2.1 z am_zero_left (am_null w)
  exact (hs_anisotropic w).trans
    ⟨fun p => ⟨p.1,eq.mp p.2⟩,fun p => ⟨p.1,eq.mpr p.2⟩⟩

theorem hp_compact_line (w : rw_marked Q e o f M D P) (ha : hp_axes Q e A) (hb : hp_axes Q e B)
    (zt : hp_coords Q e o f T z) (h : hp_wedge Q e o A B C) (ct : hp_correct Q e o true C T) :
    hs_pair Q e o true T.1 z T.1 z o ↔ hp_same Q A (o,o,o) ∨
      ∃ k, am_mul Q e o k A.1 B.1 ∧ am_mul Q e o k A.2.1 B.2.1 ∧
        am_mul Q e o k A.2.2 B.2.2 :=
  (hp_compact_null w zt).trans ((hp_zero w ct).trans (hp_dependence w ha hb h))

/-- The negative sign gives the open ball precisely at positive affine
    diagonals. A nonzero diagonal alone also admits exterior points. -/
theorem hs_ball (w : rw_marked Q e o f M D P) (h : hs_pair Q e o false e x e x r) :
    rball Q e o x ↔ ro_positive Q e o r := by
  obtain ⟨a,b,xx,ab,eb⟩ := (hs_affine w).mp h
  have ar := an_swap w (ro_back w eb (an_swap w ab))
  constructor
  · rintro ⟨i,p,d,pos,sum⟩
    have ad := (ag_rows w (ap_unique w p xx) am_refl am_refl).mp sum
    exact ro_pos_transfer w pos ((an_group w).cancel ad ar am_refl)
  exact fun pos => ⟨a,xx,r,pos,ar⟩

theorem hs_boundary (w : rw_marked Q e o f M D P) :
    hs_pair Q e o false e x e y o ↔ ap_value Q e o x y e :=
  (hs_partner_zero w).symm.trans (rball_pole_iff w)

theorem hs_ball_test (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o false e x e x r) :
    ro_positive Q e o r ↔ ∀ t u, ro_real_square Q e o t →
      (ro_less Q e o t e ∨ SameRow Q t e) → am_mul Q e o t x u →
        ¬ hs_pair Q e o false e x e u o := by
  refine (hs_ball w h).symm.trans ((rball_radial w).trans ?_)
  exact ⟨fun test t u sq le tx p => test t u sq le tx ((hs_partner_zero w).mpr p),
    fun test t u sq le tx p => test t u sq le tx ((hs_partner_zero w).mp p)⟩

theorem hs_affine_compact (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ q t, hs_read Q e o true e x e y q t :=
  (hs_domain w am_unit am_unit).mpr
    ⟨fun h => am_one_live w ((hs_anisotropic w).mp h).1,
      fun h => am_one_live w ((hs_anisotropic w).mp h).1⟩

theorem hs_affine_ball (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (hy : rball Q e o y) :
    ∃ q t, hs_read Q e o false e x e y q t ∧ ¬ SameRow Q t o ∧ ¬ SameRow Q q e := by
  have no {i j : X} (hi : rball Q e o i) (hj : rball Q e o j) :
      ¬ hs_pair Q e o false e i e j o := fun h => rball_avoid w hi hj ((hs_boundary w).mp h)
  obtain ⟨q,t,h⟩ := (hs_domain w am_unit am_unit).mpr ⟨no hx hx,no hy hy⟩
  obtain ⟨_,_,_,inc,one⟩ := hs_laws w h
  exact ⟨q,t,h,fun z => no hx hy (inc.mp z),fun z => no hx hy (one.mp z)⟩

/-- The negative sign really has null vectors. The marked unit is one. -/
theorem hs_null_unit (w : rw_marked Q e o f M D P) :
    hs_pair Q e o false e e e e o ∧ ¬ ∃ q t, hs_read Q e o false e e e e q t := by
  have hit := (hs_boundary w).mpr (ap_scalar w am_unit)
  exact ⟨hit,fun h => ((hs_domain w am_unit am_unit).mp h).1 hit⟩

#print axioms hs_anisotropic
#print axioms hp_compact_null
#print axioms hp_compact_line
#print axioms hs_ball
#print axioms hs_boundary
#print axioms hs_ball_test
#print axioms hs_affine_compact
#print axioms hs_affine_ball
#print axioms hs_null_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
