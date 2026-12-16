import SignedSkew
import ReturnOrderBall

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

variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}


/-- On positive scalar rows, membership of the plane ball is equivalent
    to lying below the unit. The plane test compares the square. -/
theorem hs_scalar_ball (w : rw_marked Q e o f M D P) (p : ro_positive Q e o t) :
    rball Q e o t ↔ ro_less Q e o t e := by
  have st := ro_self w p.1
  have axis := am_star_axis w st
  obtain ⟨a,tt,_⟩ := am_total w axis t
  have h := aq_second w (ap_scalar w axis) st (am_one_right w axis) tt
  constructor
  · rintro ⟨b,v,lt⟩
    have ae := ro_lt_rows w lt (ap_unique w v h) am_refl
    rcases ro_total w st am_star_one with te|te|et
    · exact (ro_strict w ae (am_congr w tt am_one_left te te)).elim
    · exact te
    have ta := (ro_dilate w p (am_one_right w axis) tt).mp et
    exact (ro_reverse w ae (ro_trans w et ta)).elim
  intro te
  exact ⟨a,h,rball_factor w p.1 (.inl te) te tt⟩

/-- For a positive scalar and its reciprocal the strict comparisons
    reverse. The zero extension of the table cannot occur here. -/
theorem hs_positive_inverse (w : rw_marked Q e o f M D P) (p : ro_positive Q e o a)
    (inv : ac_recip Q e o a b) :
    ro_positive Q e o b ∧ (ro_less Q e o a e ↔ ro_less Q e o e b) ∧
      (ro_less Q e o e a ↔ ro_less Q e o b e) := by
  have ab := inv.resolve_left (fun h => p.2 h.1)
  have ba := am_reverse w ab
  have pb : ro_positive Q e o b :=
    ⟨ro_quot w p.1 (ro_unit w).1 p.2 ba,fun bo => am_one_live w ((am_zero w ba).mpr (.inl bo))⟩
  have be := am_one_right w (ad_axis w ba)
  exact ⟨pb,ro_dilate w pb ba be,ro_dilate w pb be ba⟩

/-- A nonzero interior point has 0 < h(x,x) < 1. The direct reading
    is above the unit, and the denominator of the other one is below. -/
theorem hs_diagonal_levels (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (nx : ¬ SameRow Q x o) (xx : ap_value Q e o x x a) :
    (∀ t, ac_shift Q e o a t → ro_less Q e o e t) ∧
    (∀ b t, IntrinsicSum Q a b o → ac_shift Q e o b t →
      ro_positive Q e o t ∧ ro_less Q e o t e) := by
  have pa : ro_positive Q e o a := ⟨ro_diag w xx,fun ao => nx ((ah_anisotropic w xx).mp ao)⟩
  constructor
  · rintro t ⟨b,c,eb,bb,bc⟩
    have pb := ro_rise w (ro_unit w).1 pa eb
    have be := am_one_right w (ad_axis w bb)
    have lt : ro_less Q e o e b := ⟨a,pa,eb⟩
    have up := (ro_dilate w pb be bb).mp lt
    exact ro_trans w lt ((ro_dilate w pb be bc).mp (ro_trans w lt up))
  rintro b t ab ⟨u,v,eu,uu,uv⟩
  obtain ⟨c,h,d,p,cd⟩ := hx
  have ua := ro_back w eu (an_swap w ab)
  have au := an_swap w ua
  have ad := (ag_rows w (ap_unique w h xx) am_refl am_refl).mp cd
  have pu := ro_pos_transfer w p ((an_group w).cancel ad au am_refl)
  have ue : ro_less Q e o u e := ⟨a,pa,ua⟩
  have ve := rball_factor w pu.1 (.inl ue) ue uu
  exact ⟨ro_times w pu (ro_times w pu pu uu) uv,rball_factor w pu.1 (.inl ue) ve uv⟩

theorem hs_diagonal_out (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (nx : ¬ SameRow Q x o)
    (cell : ac_compact Q e o x x t ∨ ac_partner Q e o x x t) :
    ro_less Q e o e t ∧ ¬ rball Q e o t ∧ ∀ u, ac_recip Q e o t u → rball Q e o u := by
  have lt : ro_less Q e o e t := by
    rcases cell with ⟨a,xx,g⟩|⟨a,b,c,xx,ab,g,r⟩
    · exact (hs_diagonal_levels w hx nx xx).1 t g
    obtain ⟨p,ce⟩ := (hs_diagonal_levels w hx nx xx).2 b c ab g
    exact (hs_positive_inverse w p r).2.1.mp ce
  have pt := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) lt)
  refine ⟨lt,fun h => ro_reverse w lt ((hs_scalar_ball w pt).mp h),?_⟩
  intro u inv
  obtain ⟨pu,_,rev⟩ := hs_positive_inverse w pt inv
  exact (hs_scalar_ball w pu).mpr (rev.mp lt)

#print axioms hs_scalar_ball
#print axioms hs_positive_inverse
#print axioms hs_diagonal_levels
#print axioms hs_diagonal_out
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
