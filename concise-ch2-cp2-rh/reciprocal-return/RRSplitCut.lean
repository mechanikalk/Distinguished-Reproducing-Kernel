import RRSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {K L W : X → X → X → Prop} {g l k' j' h' : X}

/-- Decode the compact observation at *any* positive scalar input.
    This compares with the prior definition. The implication fixing h
    from the datum is a separate result. -/
theorem rr_cut_power (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (read : K x x c) (xu : am_mul Q e o x u e)
    (uv : IntrinsicSum Q u v e) (uu : am_mul Q e o u u h) :
    CutWeight Q e o K k j c t ↔ RRSplitPower Q e o u v h k j t := by
  constructor
  · intro term
    obtain ⟨U,V,a,b,g,H,xU,UV,Uk,Vj,ab,UU,Hg⟩ := cut_decode w kval px read term
    have uU := (am_cancel w px.2 xu xU).mpr am_refl
    have vV := (an_group w).cancel ((ag_rows w uU am_refl am_refl).mp uv) UV am_refl
    have gH := aq_comm w Hg (am_closed w ab (rpow_axis w Vj))
    exact ⟨a,b,g,rpow_base w Uk (am_rev uU),rpow_base w Vj (am_rev vV),ab,
      am_move w gH am_refl (am_congr w UU uu (am_rev uU) (am_rev uU)) am_refl⟩
  · intro term
    obtain ⟨a,b,g,uk,vj,ab,gh⟩ := term
    exact ⟨x,u,v,a,b,g,h,px,read,xu,uv,uk,vj,ab,uu,aq_comm w gh (am_closed w uu (ad_axis w uu))⟩

theorem rr_split_read (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (read : K x x c) (xu : am_mul Q e o x u e)
    (uv : IntrinsicSum Q u v e) (uu : am_mul Q e o u u h) :
    RRSplit Q e o u v h (fun k j => CutWeight Q e o K k j c) := by
  have ru := ad_axis w uu
  exact (rr_split_iff w ru (az_diff_axis w ru am_unit uv)).mpr
    (fun _ _ _ _ _ => rr_cut_power w kval px read xu uv uu)

/-- The comparison is pointwise in both directions for all output names.
    No quotient, representative function or extensionality is needed. -/
theorem rr_split_match (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (read : K x x c) (xu : am_mul Q e o x u e)
    (uv : IntrinsicSum Q u v e) (uu : am_mul Q e o u u h)
    (split : RRSplit Q e o u v h W) (ck : rc_count Q e o k) (cj : rc_count Q e o j) :
    W k j t ↔ CutWeight Q e o K k j c t := by
  have ru := ad_axis w uu
  have eq := (rr_split_iff w ru (az_diff_axis w ru am_unit uv)).mp split
  exact (eq k j t ck cj).trans (rr_cut_power w kval px read xu uv uu).symm

/-- A converse with no alignment condition on the proposed initial row.
    A match everywhere is equivalent to a match at the base. -/
theorem rr_split_exact (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (px : ro_positive Q e o x) (read : K x x c) (xu : am_mul Q e o x u e)
    (uv : IntrinsicSum Q u v e) (split : RRSplit Q e o u v h W) :
    (∀ k j t, rc_count Q e o k → rc_count Q e o j → (W k j t ↔ CutWeight Q e o K k j c t))
       ↔ am_mul Q e o u u h := by
  constructor
  · intro same
    have ru := am_star_axis w (ro_self w (cut_inverse w px xu).1)
    obtain ⟨g,uu,_⟩ := am_total w ru u
    have cut := rr_split_read w kval px read xu uv uu
    have wh := (split.1 o o h am_refl am_refl).mpr am_refl
    have val := (same o o h (rc_null am_refl) (rc_null am_refl)).mp wh
    exact am_move w uu am_refl am_refl (am_rev ((cut.1 o o h am_refl am_refl).mp val))
  · intro uu k j t ck cj
    exact rr_split_match w kval px read xu uv uu split ck cj

#print axioms rr_cut_power
#print axioms rr_split_read
#print axioms rr_split_match
#print axioms rr_split_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
