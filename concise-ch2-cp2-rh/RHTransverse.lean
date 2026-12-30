import RHCrossVolume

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- The bracket of two span vectors is their coefficient minor times
    the bracket of the two generators. This also handles dependent vectors. -/
theorem transverse_minor (w : rw_marked Q e o f M D P)
    (base : hp_det Q e o G H E d) (hu : hp_axes Q e U) (hv : hp_axes Q e V)
    (ch : hp_change Q e o G H U V r) (rd : am_mul Q e o r d i) : hp_det Q e o E U V i := by
  obtain ⟨hg,hh,he,W,gh,ew⟩ := base
  obtain ⟨Z,rz⟩ := hp_smul_total w (ad_axis w rd) W
  have ze := hp_dot_scale w (hp_dot_swap w (hp_wedge_axes w hh gh) ew) rz rd
  have vol : hp_det Q e o U V E i := ⟨hu,hv,he,Z,hp_change_wedge w hg hh gh ch rz,hp_dot_swap w he ze⟩
  exact hp_rotate_det w (hp_rotate_det w vol)

theorem transverse_scale (w : rw_marked Q e o f M D P)
    (one : hp_det Q e o G H E d) (two : hp_det Q e o G H E' t)
    (ld : am_mul Q e o l d t)
    (gu : ∃ a c, hp_span Q e o a c G H U) (gv : ∃ b d, hp_span Q e o b d G H V)
    (vol : hp_det Q e o E U V i) (ij : am_mul Q e o l i j) :
    hp_det Q e o E' U V j := by
  obtain ⟨a,c,ac⟩ := gu
  obtain ⟨b,g,bg⟩ := gv
  obtain ⟨_,_,ai,_,_⟩ := ac.1
  obtain ⟨_,_,bi,_,_⟩ := bg.1
  obtain ⟨r,det⟩ := hp_minor_total w (ad_axis w ai) (ad_axis w bi) c g
  have ch : hp_change Q e o G H U V r := ⟨a,b,c,g,det,ac,bg⟩
  have rr := hp_change_axis w ch
  obtain ⟨_,rd,_⟩ := am_total w rr d
  have ri := am_move w rd am_refl am_refl (hp_det_unique w
    (transverse_minor w one vol.2.1 vol.2.2.1 ch rd) vol)
  obtain ⟨_,rt,_⟩ := am_total w rr t
  exact transverse_minor w two vol.2.1 vol.2.2.1 ch
    (am_move w rt am_refl am_refl (az_actions w (ap_star_add w) ld rt ri ij))

/-- Any two transverse columns induce the same ratio on the common
    two-plane. Neither a metric nor a nondegenerate restriction is required. -/
theorem cross_transverse (w : rw_marked Q e o f M D P)
    (one : hp_det Q e o G H E d) (nd : ¬ SameRow Q d o)
    (two : hp_det Q e o G H E' t) (nt : ¬ SameRow Q t o)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hc : hp_axes Q e C) (hf : hp_axes Q e F)
    (ga : ∃ a c, hp_span Q e o a c G H A) (gb : ∃ a c, hp_span Q e o a c G H B)
    (gc : ∃ a c, hp_span Q e o a c G H C) (gf : ∃ a c, hp_span Q e o a c G H F) :
    LineCross Q e o (hp_det Q e o) E A B C F r ↔ LineCross Q e o (hp_det Q e o) E' A B C F r := by
  obtain ⟨l,ld⟩ := ap_divide w (hp_det_axis w one) (hp_det_axis w two) nd
  have nl := fun z => nt ((am_zero w ld).mpr (.inl z))
  have rl := ad_axis w ld
  obtain ⟨_,ll,_⟩ := am_total w rl l
  exact cross_transport w (det_volume w) one.2.2.1 ha hb hc hf ll ll (aq_live w ll nl nl) rl rl
    (transverse_scale w one two ld gc ga) (transverse_scale w one two ld gf gb)
    (transverse_scale w one two ld gc gb) (transverse_scale w one two ld gf ga)

#print axioms transverse_minor
#print axioms transverse_scale
#print axioms cross_transverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
