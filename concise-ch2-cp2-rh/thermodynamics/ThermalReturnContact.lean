import ThermalNearestContact
import ThermalBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f x a d m z p : X}

/-- A single compact output has a nearest contact. Every minimizer
    yields its reciprocal squared radius and a blank partner entry. -/
theorem thermal_return_contact_at (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x a) (xd : K x x d) :
    ∃ m, ap_value Q e o d d m ∧ RadialLe Q e o e m ∧ ro_less Q e o a m ∧
      (∃ z p, NearestContact Q e o (SameRow Q d) z p) ∧
      ∀ z p, NearestContact Q e o (SameRow Q d) z p →
        am_mul Q e o m p e ∧ Q d z ∧ L d z o := by
  obtain ⟨h,hx,cube⟩ := (hs_compact w).mp ((kc _ _ _).mp xd)
  have pd := cube_positive w cube (compact_positive w hx)
  have ea := (shell_equations (m:=o) w xx).1.mp hx
  obtain ⟨c,hh,hc⟩ := cube
  obtain ⟨m,g,dd,lt,hg,ng,_⟩ := thermal_radius_step w xx ea hh hc
  have em : RadialLe Q e o e m :=
    thermal_le_trans w ⟨a,ro_diag w xx,ea⟩ ⟨g,ng,hg⟩
  have top : RadiusPeak Q e o (SameRow Q d) d m := by
    refine ⟨am_refl,dd,?_⟩
    intro y i dy yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w dd dy dy am_refl))
  obtain ⟨v,dv,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  have dm := am_move w dv am_refl am_refl
    (ap_unique w (norm_pair_axis w ⟨d,ro_self w pd.1,dv⟩) dd)
  obtain ⟨u,_,du,_⟩ := thermal_divide w pd (ro_unit w)
  obtain ⟨p,_,mp,_,_,near,unique,_⟩ := thermal_nearest_contact w ee top
    (fun _ _ dy _ _ => am_rev dy) pd dm du
  refine ⟨m,dd,em,lt,⟨u,p,near⟩,?_⟩
  intro z t least
  have tp := (unique z t least).2
  obtain ⟨y,dy,yz⟩ := least.1
  have hit := (dy z).mpr yz
  exact ⟨am_move w mp am_refl (am_rev tp) am_refl,hit,
    ((thermal_contact_cell w ee kc lp).2 d z).1.mpr hit⟩

/-- The nearest contact is available directly from a diagonal
    evaluation, with no retained collection or evolution rule. -/
theorem thermal_return_contact (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x a) :
    ∃ d m z p, K x x d ∧ ap_value Q e o d d m ∧ RadialLe Q e o e m ∧
      ro_less Q e o a m ∧ NearestContact Q e o (SameRow Q d) z p ∧
      Q d z ∧ L d z o ∧ am_mul Q e o m p e := by
  obtain ⟨d,xd,_⟩ := (compact_entries w kc).2.2 x
  obtain ⟨m,dd,em,lt,⟨z,p,near⟩,read⟩ := thermal_return_contact_at w ee kc lp xx xd
  obtain ⟨mp,hit,blank⟩ := read z p near
  exact ⟨d,m,z,p,xd,dd,em,lt,near,hit,blank,mp⟩

/-- The same conclusions hold for any representatives of the
    output, its squared radius and the nearest contact. -/
theorem thermal_return_inverse (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x a) (xd : K x x d) (dd : ap_value Q e o d d m)
    (near : NearestContact Q e o (SameRow Q d) z p) :
    RadialLe Q e o e m ∧ ro_less Q e o a m ∧ am_mul Q e o m p e ∧ Q d z ∧ L d z o := by
  obtain ⟨n,dn,en,lt,_,read⟩ := thermal_return_contact_at w ee kc lp xx xd
  have nm := ap_unique w dn dd
  obtain ⟨np,hit,blank⟩ := read z p near
  exact ⟨thermal_le_trans w en (thermal_le_same w nm),ro_lt_rows w lt am_refl nm,
    am_move w np nm am_refl am_refl,hit,blank⟩

#print axioms thermal_return_contact_at
#print axioms thermal_return_contact
#print axioms thermal_return_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
