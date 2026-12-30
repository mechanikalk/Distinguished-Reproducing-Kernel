import ParticleCovarianceReturn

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

/-- A proportional reading has the same gain. -/
theorem particle_probe_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (gain : MotionGain Q e o R' F' a)
    (ratio : SectionRatio Q e o F' W' s) :
    MotionGain Q e o R' W' a := by
  intro x y i j xy xi yj
  obtain ⟨b,xb⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨c,yc⟩ := (particle_span w kc two three pf.1 y).1
  exact particle_trace_commute w (gain x y b c xy xb yc) (ratio _ _ _ xb xi) (ratio _ _ _ yc yj)

/-- A single zero on the other axis determines both gains in the
    moving frame. The converse uses the distinct critical phases. -/
theorem particle_probe_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b) (base : PlaneFrame Q e o e u v)
    (first : ∀ x z, F' x z ↔ ap_value Q e o x u z)
    (second : ∀ x z, G' x z ↔ ap_value Q e o x v z)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pair : PairResolution Q e o W' Z') (kr : TableAction K R') (ku : TableAction K U')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (wu : MotionGain Q e o U' W' a) (zu : MotionGain Q e o U' Z' b) :
    W' v o ↔ Equivalent U' R' := by
  obtain ⟨p,q,frame,wp,zq⟩ := (particle_resolution_labels w kc lp).mp pair
  constructor
  · intro zero
    have pv := ap_swap w ((wp v o).mp zero) am_star_zero
    have np : ¬ SameRow Q p o := fun h => frame.1 ((ah_anisotropic w frame.2.1).mpr h)
    have nv : ¬ SameRow Q v o := fun h => base.1 ((ah_anisotropic w base.2.2.1).mpr h)
    obtain ⟨_,vq⟩ := (particle_primitive_perp w np nv pv q).mp frame.2.2.2
    have vu := ap_swap w base.2.2.2 am_star_zero
    have uq := ap_swap w (ap_linear w vu vq (am_zero_right w (ad_axis w vq))) am_star_zero
    have swap : PlaneFrame Q e o e v u := ⟨base.1,base.2.2.1,base.2.1,vu⟩
    obtain ⟨_,_,fw⟩ := particle_factor_axis w base first wp frame.2.1 zero
    obtain ⟨_,_,gz⟩ := particle_factor_axis w swap second zq frame.2.2.1 ((zq u o).mpr uq)
    exact particle_factor_unique w kc lp pair ku kr wu zu
      (particle_probe_gain w kc two three pf fr fw) (particle_probe_gain w kc two three pg gr gz)
      am_refl am_refl
  intro same
  have rev := sixth_reverse w ph
  obtain ⟨y,vy⟩ := kr.total v
  obtain ⟨s,vs,_⟩ := ap_total w v p
  have by' := particle_factor_eigen w kc lp second kr (particle_factor_six w rev).1 rev.2.2 gr vy
  obtain ⟨d,bs,_⟩ := am_total w ph.1 s
  have as' := wu v y s d ((same _ _).mpr vy) ((wp v s).mpr vs)
    ((wp y d).mpr (ap_linear w vs by' bs))
  rcases ro_cases w s with so|nz
  · exact (wp v o).mpr (ap_compat w vs am_refl am_refl so)
  exact False.elim ((particle_factor_six w ph).2.2.2.1 (particle_action_cancel w nz as' bs))

#print axioms particle_probe_gain
#print axioms particle_probe_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
