import SightReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y a b p : X}
variable {K L : X → X → X → Prop}

/-- Double the first input of a collision. The two shifted cubes at the
    new cell differ, since equality would repeat the collision at both scales.
    The partner is a genuine reciprocal there. -/
theorem fibre_change (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (yx : ap_value Q e o y x b)
    (ne : ¬ SameRow Q a b) (ab : IntrinsicSum Q a b o)
    (now : SameCell K L x y y x) (xp : IntrinsicSum Q x x p) :
    ∃ r k l n h, ap_value Q e o p y r ∧ K p y k ∧ L p y l ∧
      IntrinsicSum Q r n o ∧ ac_recip Q e o h l ∧ SightBalance Q e o r n k h ∧
      ¬ SameRow Q k h ∧ am_mul Q e o h l e := by
  have dbl := (sight_scale w).1
  obtain ⟨q,yq⟩ := dbl y
  obtain ⟨r,aa⟩ := dbl a
  obtain ⟨n,bb⟩ := dbl b
  obtain ⟨t,rt,two,_⟩ := ah_sum w am_unit am_unit
  have rn := ag_distrib w ab ((ri_double w two).mpr aa) ((ri_double w two).mpr bb)
    (am_zero_right w rt)
  have py := ap_add w xy xy xp aa
  have qx := ap_add w yx yx yq bb
  obtain ⟨k,rk,_⟩ := ac_shift_total w py.1
  obtain ⟨h,nh,ah⟩ := ac_shift_total w qx.1
  obtain ⟨l,inv⟩ := ac_recip_total w ah
  have pk := (kc _ _ _).mpr ⟨r,py,rk⟩
  have pl := (lc _ _ _).mpr ⟨r,n,h,py,rn,nh,inv⟩
  refine ⟨r,k,l,n,h,py,pk,pl,rn,inv,sight_balance w rn rk nh,?_,?_⟩
  · intro eq
    have rh := hs_shift_move w rk am_refl eq
    have hit : hs_match K L p y q x :=
      ⟨⟨h,(kc _ _ _).mpr ⟨r,py,rh⟩,(kc _ _ _).mpr ⟨n,qx,nh⟩⟩,
        l,pl,(lc _ _ _).mpr ⟨n,r,h,qx,an_swap w rn,rh,inv⟩⟩
    exact ne ((sight_two w kc lc xy yx xp yq).mpr ⟨now,(sight_cell w kc lc).mp hit⟩)
  -- A vanishing shift would put its adjoint at zero as well.
  apply inv.resolve_left
  intro bad
  have en := (ac_shift_zero w nh).mp bad.1
  obtain ⟨_,_,ba,_⟩ := am_star_total w yx.1
  have star := am_star_move w ba am_refl (ap_unique w (ap_swap w yx ba) xy)
  obtain ⟨_,er⟩ := (an_group w).reversible.toProbeSum.total e r
  have vo := am_star_congr w (ap_star_add w am_star_one (ap_star_add w star star bb aa) en er)
    am_star_zero am_refl
  exact ne (ri_half_unique w aa bb (an_unique w ((ag_rows w am_refl am_refl vo).mp er) en))

#print axioms fibre_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
