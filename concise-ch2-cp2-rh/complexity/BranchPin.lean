import BranchContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {p r : X}

/-- Two readings agree exactly when the difference pairs to zero. -/
theorem branch_difference (w : rw_marked Q e o f M D P)
    (dy : IntrinsicSum Q y d x) (yt : ap_value Q e o y t b) :
    ap_value Q e o x t b ↔ ap_value Q e o d t o := by
  have g := an_group w
  have bo := (g.reversible.toProbeSum.zero (ra_origin w) b).2
  constructor
  · intro xt
    obtain ⟨u,dt,_⟩ := ap_total w d t
    obtain ⟨v,bu⟩ := g.reversible.toProbeSum.total b u
    have vb := ap_unique w (ap_add w yt dt dy bu) xt
    exact ap_compat w dt am_refl am_refl (g.cancel bu bo vb)
  exact fun dt => ap_add w yt dt dy bo

/-- Look for a point where the two rows agree and which reproduces
    every reading they share. Split off the difference x - y. -/
theorem branch_pin (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ p, (∃ b, ap_value Q e o x p b ∧ ap_value Q e o y p b) ∧
      ∀ t b, ap_value Q e o x t b → ap_value Q e o y t b → ap_value Q e o p t b := by
  have g := an_group w
  have sum := g.reversible.toProbeSum
  have zero := sum.zero (ra_origin w)
  obtain ⟨n,yn,_⟩ := g.inverse y
  obtain ⟨d,nd⟩ := sum.total n x
  have dy := az_rotate w yn nd (zero x).1
  obtain ⟨a,r,p,ad,rp,pd⟩ := hs_ray_split w d x
  obtain ⟨b,yp,_⟩ := ap_total w y p
  have dp := ap_swap w pd am_star_zero
  refine ⟨p,⟨b,(branch_difference w dy yp).mpr dp,yp⟩,?_⟩
  intro t c xt yt
  have dt := (branch_difference w dy yt).mp xt
  have rt := ap_linear w dt ad (am_zero_right w (ad_axis w ad))
  obtain ⟨i,pt,_⟩ := ap_total w p t
  have xi := ap_add w rt pt rp (zero i).1
  exact ap_compat w pt am_refl am_refl (ap_unique w xi xt)

/-- Each candidate must reproduce the reading at the other one. -/
theorem branch_pin_unique (w : rw_marked Q e o f M D P)
    (atP : ∃ b, ap_value Q e o x p b ∧ ap_value Q e o y p b)
    (atR : ∃ b, ap_value Q e o x r b ∧ ap_value Q e o y r b)
    (first : ∀ t b, ap_value Q e o x t b → ap_value Q e o y t b → ap_value Q e o p t b)
    (second : ∀ t b, ap_value Q e o x t b → ap_value Q e o y t b → ap_value Q e o r t b) :
    SameRow Q p r := by
  obtain ⟨_,xp,yp⟩ := atP
  obtain ⟨_,xr,yr⟩ := atR
  exact hs_probe_identify w (first _ _ xp yp) (second _ _ xp yp)
    (first _ _ xr yr) (second _ _ xr yr)

#print axioms branch_difference
#print axioms branch_pin
#print axioms branch_pin_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
