import ParticleCyclicReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Resolve against the point with two unit readings. The two gains
    add to one. Preservation gives the other diagonal entries and
    the sum of the two images fixes their remaining comparisons. -/
theorem particle_metric_points (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (neg : IntrinsicSum Q e g o)
    (pair : PairResolution Q e o F' G') (fx : F' x e) (gx : G' x e)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ph : SixthPair Q e o a b) (xy : R' x y) (xz : S' x z) :
    ap_value Q e o x x r ∧ ap_value Q e o y y r ∧ ap_value Q e o z z r ∧
    ap_value Q e o x y e ∧ ap_value Q e o y x e ∧ ap_value Q e o x z e ∧
    ap_value Q e o z x e ∧ ap_value Q e o y z g ∧ ap_value Q e o z y g := by
  have law := an_group w
  have read : ∀ u p q d, F' u p → G' u q → IntrinsicSum Q p q d → ap_value Q e o u x d := by
    intro u p q d fu gu sum
    obtain ⟨i,j,v,t,k,ei,ej,pv,qt,vt,out⟩ := pair.2.2 u x p q e e fu gu fx gx
    have vp := am_congr w pv (am_one_right w (ad_axis w pv)) am_refl
      (am_star_congr w ei am_star_one am_refl)
    have tq := am_congr w qt (am_one_right w (ad_axis w qt)) am_refl
      (am_star_congr w ej am_star_one am_refl)
    exact ap_compat w out am_refl am_refl (law.single ((ag_rows w vp tq am_refl).mp vt) sum)
  have xx := read x e e r fx gx two
  have yy := (hs_action_linear w kc lp ck).1 xy xy xx
  have zz := (hs_action_linear w kc lp dk).1 xz xz xx
  obtain ⟨c,fc⟩ := pair.1.1 y
  obtain ⟨d,gd⟩ := pair.2.1.1 y
  have fy := pair.1.2 y c a fc (am_congr w (fr x y e c xy fx fc)
    (am_one_right w (ad_axis w ph.2.2)) am_refl am_refl)
  have gy := pair.2.1.2 y d b gd (am_congr w (gr x y e d xy gx gd)
    (am_one_right w ph.1) am_refl am_refl)
  have yx := read y a b e fy gy ph.2.1
  have first := ap_swap w yx am_star_one
  have rest : ∀ t i j k, ap_value Q e o y t i → ap_value Q e o x t j →
      IntrinsicSum Q i k j → ap_value Q e o z t k := by
    intro t i j k yt xt ik
    obtain ⟨p,zt,_⟩ := ap_total w z t
    obtain ⟨u,ip⟩ := law.reversible.toProbeSum.total i p
    have uj := ap_unique w (ap_add w yt zt (back x y z xy xz) ip) xt
    exact ap_compat w zt am_refl am_refl (law.cancel ip ik uj)
  have zx := rest x e r e yx xx two
  have rg := defect_assoc w two neg (law.reversible.toProbeSum.zero (ra_origin w) e).2
  have zy := rest y r e g yy first rg
  exact ⟨xx,yy,zz,first,yx,ap_swap w zx am_star_one,zx,ap_swap w zy (an_self w neg),zy⟩

#print axioms particle_metric_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
