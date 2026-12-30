import ParticleOperatorReturn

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

/-- A blank reading of a homogeneous section stays blank after
    weighting. This also covers a product of order outside the
    live range. No decidability for vanishing of a graph is needed. -/
theorem particle_grade_blank (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (graph : WeightedSections Q e o K I J N W F' G')
    (power : SectionPower Q e o F' j) (fy : F' x y) (gz : G' x z)
    (yo : SameRow Q y o) : SameRow Q z o := by
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have blank : RayLaw Q e o F' x o o o o := by
    intro s u v sx fv
    obtain ⟨_,_,_,py,fh⟩ := power _ _ _ _ sx fy
    have vo := am_trans (particle_section_single w kc two three graph.1 fv fh)
      ((am_zero w py).mpr (.inr yo))
    have rs := ad_axis w sx
    obtain ⟨_,ss,_⟩ := am_total w rs s
    have zo := am_zero_right w (am_closed w ss rs)
    exact ⟨_,o,o,o,o,o,ss,zo,zo,oo,oo,am_zero_right w rs,
      (ag_rows w am_refl am_refl (am_rev vo)).mp oo⟩
  exact particle_blend_same w (particle_weighted_read w kc two three graph blank gz)
    ⟨o,o,o,o,o,o,am_zero_right w ri,am_zero_right w rj,am_zero_right w rn,am_zero_right w rw,oo,oo,oo⟩

/-- The three measured increments give one affine action on
    every homogeneous input, even where its value is blank. -/
theorem particle_grade_value (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (unit : SameRow Q I e) (steps : IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W)
    (graph : WeightedSections Q e o K I J N W F' G')
    (power : SectionPower Q e o F' j) (fy : F' x y) (gz : G' x z)
    (dj : am_mul Q e o d j a) (ea : IntrinsicSum Q e a b) : am_mul Q e o b y z := by
  have rd := ad_axis w dj
  obtain ⟨_,_,pj,_,_⟩ := power e x x y am_one_left fy
  have rj' := am_star_axis w (rc_self w (rpow_count pj))
  rcases ro_cases w y with yo | ny
  · have zo := particle_grade_blank w kc two three ri rj rn rw graph power fy gz yo
    have rb := an_sum_axis w am_unit (am_closed w dj rj') ea
    exact am_move w (am_zero_right w rb) am_refl (am_rev yo) (am_rev zo)
  have order : SectionOrder Q e o K j := ⟨F',graph.1,⟨x,y,fy,ny⟩,power⟩
  have pure := particle_weighted_scalar w kc lp two three ri rj rn rw graph fy gz
  obtain ⟨ij,jn,nw⟩ := steps
  have ed := (ag_rows w unit am_refl am_refl).mp ij
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have nextStep : ∀ {m n A B C}, IntrinsicSum Q m e n → am_mul Q e o d m A →
      am_mul Q e o d n a → IntrinsicSum Q e A B → IntrinsicSum Q B d C → IntrinsicSum Q e a C :=
    fun {_ _ _ _ _} mn dm dn ea' bd => az_rotate w ea' (ag_distrib w mn dm (am_one_right w rd) dn) bd
  rcases (particle_spectrum w kc two three).mp order with jo | je | jr | jt
  · have ao := am_congr w dj (am_zero_right w rd) am_refl jo
    have be := (an_group w).single ((ag_rows w am_refl ao am_refl).mp ea) (zero e).2
    exact am_move w (pure.1 (particle_power_rows w power jo)) (am_trans unit (am_rev be)) am_refl am_refl
  · have da := am_congr w (am_one_right w rd) dj am_refl (am_rev je)
    have jb := (an_group w).single ((ag_rows w am_refl da am_refl).mp ed) ea
    exact am_move w (pure.2.1 (particle_power_rows w power je)) jb am_refl am_refl
  · have en := nextStep two (am_one_right w rd) (am_move w dj am_refl jr am_refl) ed jn
    exact am_move w (pure.2.2.1 (particle_power_rows w power jr)) ((an_group w).single en ea) am_refl am_refl
  obtain ⟨v,dr,_⟩ := am_total w rd r
  have en := az_rotate w ed (ag_distrib w two (am_one_right w rd) (am_one_right w rd) dr) jn
  have ew := nextStep three dr (am_move w dj am_refl jt am_refl) en nw
  exact am_move w (pure.2.2.2 (particle_power_rows w power jt)) ((an_group w).single ew ea) am_refl am_refl

#print axioms particle_grade_blank
#print axioms particle_grade_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
