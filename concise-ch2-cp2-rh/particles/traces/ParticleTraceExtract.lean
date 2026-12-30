import ParticleTraceRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Read the mixed product from the three evaluations of the whole
    quadratic. Returning its graph also handles a zero product value. -/
theorem particle_trace_extract (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (ga : TraceGain Q e o R' S' A' g) (gb : TraceGain Q e o R' S' B' r) :
    let H' := SectionAdd Q A' B'
    ∀ x y z i j k d v, R' x y → S' x z → H' x i → H' y j → H' z k →
      IntrinsicSum Q j k d → IntrinsicSum Q i d v → ∀ b, B' x b ↔ am_mul Q e o t b v := by
  intro H' x y z i j k d v xy xz ix jy kz jk id' b
  obtain ⟨a,c,ax,cx,ac⟩ := ix
  obtain ⟨p,q,py,qy,pq⟩ := jy
  obtain ⟨m,n,mz,nz,mn⟩ := kz
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,pm⟩ := add p m
  obtain ⟨l,qn⟩ := add q n
  have au := (an_left w neg).mp (ga x y z a p m u xy xz ax py mz pm)
  have rc := gb x y z c q n l xy xz cx qy nz qn
  have ul := raq_medial w pq mn pm qn jk
  have cr := rc_succ (count_one w) two
  obtain ⟨w',tc,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cr three))) c
  have cw := ad_right w (an_group w) (an_swap w three) am_one_left rc tc
  have wv := raq_medial w ac ul au cw id'
  have tv := am_move w tc am_refl am_refl
    ((an_group w).single ((an_group w).reversible.toProbeSum.zero (ra_origin w) w').1 wv)
  exact ⟨fun bx => am_move w tv am_refl (particle_section_single w kc two three sb cx bx) am_refl,
    fun tb => particle_section_rows w kc sb cx ((am_cancel w (roc_live w cr three) tv tb).mpr am_refl)⟩

#print axioms particle_trace_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
