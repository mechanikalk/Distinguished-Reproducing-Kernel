import ParticleMixingReturn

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A sign on a section acts on any multiple of that section. -/
theorem particle_rotation_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (p : PowerSpace Q e o K r H') (gain : MotionGain Q e o T' H' g)
    (rg : Aligned Q e g) (ra : Aligned Q e a)
    (xy : T' x y) (xi : H' x i) (ai : am_mul Q e o a i j) (gj : am_mul Q e o g j k) :
    SectionScale Q e o a H' y k := by
  obtain ⟨l,yl⟩ := (particle_span w kc two three p.1 y).1
  obtain ⟨_,ga,_⟩ := am_total w rg a
  exact ⟨l,yl,particle_reassociate w (aq_comm w ga ra) (gain _ _ _ _ xy xi yl)
    (am_compose w ga ai gj)⟩

/-- A live first coefficient allows extraction of its full graph by
    comparing a single section before and after the area motion. -/
theorem particle_rotation_pick (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (kt : TableAction K T') (lt : TableAction L T')
    (gh : MotionGain Q e o T' H' e) (gi : MotionGain Q e o T' I' g)
    (gj : MotionGain Q e o T' J' g)
    (sub : ∀ D', 𝒮 D' → PowerSpace Q e o K r D')
    (lin : LinearFamily Q e o 𝒮)
    (same : ∀ D' E', 𝒮 D' → Equivalent D' E' → 𝒮 E')
    (stable : ∀ D' E', 𝒮 D' → SectionMove T' E' D' → 𝒮 E')
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c)
    (na : ¬ SameRow Q a o) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    𝒮 (mix H' I' J' a b c) → 𝒮 H' := by
  intro mix mem
  have rg := (an_axis w neg).1
  obtain ⟨D',_,pull⟩ := particle_space_pull (particle_power_space w kc lp r) kt lt (sub _ mem)
  have md : 𝒮 D' := stable _ _ mem (fun {_ _} xy z => pull _ _ z xy)
  obtain ⟨F',_,mf,_,pick⟩ := particle_linear_pair w lin neg am_unit (am_one_live w) mem md
  obtain ⟨d,rd,_,_,_,da,_⟩ := am_inverse w ra na
  have out := lin.1 d _ rd mf
  apply same _ _ out
  apply particle_tripod_equal w kc two three (sub _ out) ph
  intro x
  obtain ⟨y,xy⟩ := kt.total x
  obtain ⟨i,xi⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨j,xj⟩ := (particle_span w kc two three pi.1 x).1
  obtain ⟨k,xk⟩ := (particle_span w kc two three pj.1 x).1
  obtain ⟨A,ai,_⟩ := am_total w ra i
  obtain ⟨B,bj,_⟩ := am_total w rb j
  obtain ⟨C,ck,_⟩ := am_total w rc k
  obtain ⟨E,bc⟩ := (an_group w).reversible.toProbeSum.total B C
  obtain ⟨M,ae⟩ := (an_group w).reversible.toProbeSum.total A E
  obtain ⟨P,gb,_⟩ := am_total w rg B
  obtain ⟨S,gc,_⟩ := am_total w rg C
  obtain ⟨W,ge,_⟩ := am_total w rg E
  obtain ⟨N,aw⟩ := (an_group w).reversible.toProbeSum.total A W
  have xm : mix H' I' J' a b c x M := ⟨A,E,⟨i,xi,ai⟩,⟨B,C,⟨j,xj,bj⟩,⟨k,xk,ck⟩,bc⟩,ae⟩
  have xn : D' x N := (pull _ _ N xy).mpr
    ⟨A,W,particle_rotation_scale w kc two three ph gh am_unit ra xy xi ai am_one_left,
      ⟨P,S,particle_rotation_scale w kc two three pi gi rg rb xy xj bj gb,
        particle_rotation_scale w kc two three pj gj rg rc xy xk ck gc,ag_distrib w bc gb gc ge⟩,aw⟩
  have fa := (pick x A E E W M N xm xn am_one_left ge ae aw).1
  exact ⟨i,⟨A,fa,particle_reassociate w da ai am_one_left⟩,xi⟩

#print axioms particle_rotation_scale
#print axioms particle_rotation_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
