import ParticleThirdCensus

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

/-- Even if the number used to rescale both gains is left unknown,
    making the two responses one unit apart recovers that number. -/
theorem particle_third_scale (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (tp : am_mul Q e o t p r) (tn : am_mul Q e o t n g) (gap : IntrinsicSum Q e n p) :
    ∀ m x y, (am_mul Q e o m x r ∧ am_mul Q e o m y g ∧ IntrinsicSum Q e y x) ↔
      SameRow Q m t ∧ SameRow Q x p ∧ SameRow Q y n := by
  have law := an_group w
  have nt := roc_live w (rc_succ (count_one w) two) three
  intro m x y
  constructor
  · rintro ⟨mx,my,step⟩
    have mg := ag_distrib w step (am_one_right w (ad_axis w mx)) my mx
    have mt := law.single (az_rotate w neg (an_swap w mg)
      (law.reversible.toProbeSum.zero (ra_origin w) m).1) (an_swap w three)
    exact ⟨mt,(am_cancel w nt (am_move w mx mt am_refl am_refl) tp).mpr am_refl,
      (am_cancel w nt (am_move w my mt am_refl am_refl) tn).mpr am_refl⟩
  rintro ⟨mt,xp,yn⟩
  exact ⟨am_move w tp (am_rev mt) (am_rev xp) am_refl,
    am_move w tn (am_rev mt) (am_rev yn) am_refl,(ag_rows w am_refl yn xp).mpr gap⟩

/-- The same row can be observed directly as the contribution of
    the two other images in the three-term average. -/
theorem particle_third_average (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K r F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (td : am_mul Q e o t d e) (gain : CensusGain Q e o K R' S' F' q) :
    ∀ x y z a b c, R' x y → S' x z → F' x a → F' y b → F' z c →
      ∃ i j u v, am_mul Q e o d a i ∧ am_mul Q e o q a j ∧
        IntrinsicSum Q b c u ∧ am_mul Q e o t j u ∧ IntrinsicSum Q i j v ∧
        ∀ l, IntrinsicSum Q a u l ↔ am_mul Q e o t v l := by
  obtain ⟨s,ts,resp⟩ := (particle_third_census w kc two three pf live).mp gain
  have law := an_group w
  intro x y z a b c xy xz fa fb fc
  obtain ⟨i,di,_⟩ := am_total w (ad_axis w (am_reverse w td)) a
  obtain ⟨u,bc⟩ := law.reversible.toProbeSum.total b c
  have su := resp x y z a b c u xy xz fa fb fc bc
  have rs := ad_axis w su
  have aq := am_closed w (show am_mul Q e o d s q from by
    obtain ⟨m,dm,_⟩ := am_total w (ad_axis w (am_reverse w td)) s
    exact am_move w dm am_refl am_refl
      (am_congr w (am_compose w (am_reverse w td) ts dm) am_one_left am_refl am_refl)) rs
  obtain ⟨j,qj,_⟩ := am_total w aq a
  have rt := ad_axis w td
  have ti : am_mul Q e o t i a := by
    obtain ⟨m,tm,_⟩ := am_total w rt i
    exact am_move w tm am_refl am_refl
      (am_congr w (am_compose w td di tm) am_one_left am_refl am_refl)
  have tj : am_mul Q e o t j u := by
    obtain ⟨m,tm,_⟩ := am_total w rt j
    exact am_move w tm am_refl am_refl
      (am_congr w (am_compose w ts qj tm) su am_refl am_refl)
  obtain ⟨v,ij⟩ := law.reversible.toProbeSum.total i j
  refine ⟨i,j,u,v,di,qj,bc,tj,ij,?_⟩
  intro l
  constructor
  · intro au
    obtain ⟨m,tm,_⟩ := am_total w rt v
    exact am_move w tm am_refl am_refl (law.single (ag_distrib w ij ti tj tm) au)
  exact fun tv => ag_distrib w ij ti tj tv

#print axioms particle_third_scale
#print axioms particle_third_average
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
