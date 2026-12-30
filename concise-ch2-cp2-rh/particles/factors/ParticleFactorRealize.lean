import ParticleFactorScale
import ParticleFactorSix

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

/-- Each of the two phase assignments is realized by a common motion.
    The construction compares exact outputs at the original unit. -/
theorem particle_factor_realize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G') (ph : SixthPair Q e o a b) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b := by
  have star := (particle_factor_six w ph).1
  obtain ⟨A',B',scaled,fa,gb⟩ := particle_factor_scale w kc lp two three pair
    (a:=a) (b:=b) ⟨b,star,ph.2.2⟩ ⟨a,am_star_rev w star,am_reverse w ph.2.2⟩
  obtain ⟨R',ck,cl,graph,_⟩ := particle_square_motion w kc lp scaled pair
  exact ⟨R',ck,cl,fun x y i j xy fi fj => fa x i j fi (((graph x y).mp xy j).1.mpr fj),
    fun x y i j xy gi gj => gb x i j gi (((graph x y).mp xy j).2.mpr gj)⟩

theorem particle_factor_preserve (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (prod : SectionProduct Q e o F' G' H')
    (ab : am_mul Q e o a b e) (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b) :
    SectionMove R' H' H' := by
  intro x y xy z
  obtain ⟨i,fi⟩ := pair.1.1 x
  obtain ⟨j,gj⟩ := pair.2.1.1 x
  obtain ⟨l,fl⟩ := pair.1.1 y
  obtain ⟨m,gm⟩ := pair.2.1.1 y
  obtain ⟨s,hs⟩ := (particle_span w kc two three sh x).1
  obtain ⟨t,ht⟩ := (particle_span w kc two three sh y).1
  have lm := aq_quad w ab (prod x i j s fi gj hs) (fr x y i l xy fi fl) (gr x y j m xy gj gm) am_one_left
  have st := am_congr w lm (prod y l m t fl gm ht) am_refl am_refl
  exact ⟨fun hz => particle_section_rows w kc sh ht
    (am_trans (am_rev st) (particle_section_single w kc two three sh hs hz)),
    fun hz => particle_section_rows w kc sh hs
      (am_trans st (particle_section_single w kc two three sh ht hz))⟩

/-- The sum of the two outputs has both original coordinates. -/
theorem particle_factor_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G') (ph : SixthPair Q e o a b)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a) :
    ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x := by
  obtain ⟨u,v,basis,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  intro x y z xy xz
  obtain ⟨i,fi⟩ := pair.1.1 x
  obtain ⟨j,gj⟩ := pair.2.1.1 x
  obtain ⟨l,fl⟩ := pair.1.1 y
  obtain ⟨m,gm⟩ := pair.2.1.1 y
  obtain ⟨n,fn⟩ := pair.1.1 z
  obtain ⟨p,gp⟩ := pair.2.1.1 z
  have law := an_group w
  obtain ⟨t,yz⟩ := law.reversible.toProbeSum.total y z
  have ln := ad_right w law ph.2.1 (fr x y i l xy fi fl) (fs x z i n xz fi fn) am_one_left
  have mp := ad_right w law (an_swap w ph.2.1) (gr x y j m xy gj gm) (gs x z j p xz gj gp) am_one_left
  have tu := ap_add w ((first y l).mp fl) ((first z n).mp fn) yz ln
  have tv := ap_add w ((second y m).mp gm) ((second z p).mp gp) yz mp
  have tx := frame_separates w basis tu ((first x i).mp fi) tv ((second x j).mp gj)
  exact (ag_rows w am_refl am_refl tx).mp yz

#print axioms particle_factor_realize
#print axioms particle_factor_preserve
#print axioms particle_factor_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
