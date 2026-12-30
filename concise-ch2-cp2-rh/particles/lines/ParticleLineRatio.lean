import ParticleLineReports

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

/-- Once the responding position is known the complete graph
    is fixed by a single scalar. Comparison includes the axis
    omitted by the affine chart. -/
theorem particle_line_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (sg : PowerSpace Q e o K j G')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (index : SectionOrder Q e o K n)
    (first : AxisWeight Q e o K L n F') (second : AxisWeight Q e o K L n G') :
    ∃ l, SectionRatio Q e o F' G' l ∧ ∀ p, SectionRatio Q e o F' G' p → SameRow Q p l := by
  obtain ⟨a,b,c,d,ra,rb,rc,rd,chart,_⟩ := particle_chart_complete w kc two three four order sf.1 sf.2
  obtain ⟨A,B,C,D,rA,rB,rC,rD,read,_,test⟩ := particle_chart_complete w kc two three four order sg.1 sg.2
  obtain ⟨aa,bb,cc,dd⟩ := (particle_line_support w kc lp two three four order sf chart index).mp first
  obtain ⟨AA,BB,CC,DD⟩ := (particle_line_support w kc lp two three four order sg read index).mp second
  have empty : ∀ {x y u l}, (¬ SameRow Q x o → SameRow Q u n) →
      (¬ SameRow Q y o → SameRow Q u n) → Aligned Q e l → ¬ SameRow Q u n →
      am_mul Q e o l x y := by
    intro x y u l left right rl diff
    have xo := (ro_cases w x).resolve_right (fun nx => diff (left nx))
    have yo := (ro_cases w y).resolve_right (fun ny => diff (right ny))
    exact am_move w (am_zero_right w rl) am_refl (am_rev xo) (am_rev yo)
  have oe := roc_next w ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have er := roc_next w two
  have rt := roc_next w three
  have or' := ro_trans w oe er
  have et := ro_trans w er rt
  have ot := ro_trans w oe et
  have ratio : ∃ l, am_mul Q e o l a A ∧ am_mul Q e o l b B ∧
      am_mul Q e o l c C ∧ am_mul Q e o l d D := by
    rcases (particle_line_live w kc lp two three four order sf chart).mp live with na|nb|nc|nd
    · obtain ⟨l,value⟩ := ap_divide w ra rA na
      have rl := ad_axis w value
      exact ⟨l,value,
        empty bb BB rl (fun eq => ro_strict w oe (am_trans (aa na) (am_rev eq))),
        empty cc CC rl (fun eq => ro_strict w or' (am_trans (aa na) (am_rev eq))),
        empty dd DD rl (fun eq => ro_strict w ot (am_trans (aa na) (am_rev eq)))⟩
    · obtain ⟨l,value⟩ := ap_divide w rb rB nb
      have rl := ad_axis w value
      exact ⟨l,empty aa AA rl (fun eq => ro_strict w oe (am_trans eq (am_rev (bb nb)))),
        value,
        empty cc CC rl (fun eq => ro_strict w er (am_trans (bb nb) (am_rev eq))),
        empty dd DD rl (fun eq => ro_strict w et (am_trans (bb nb) (am_rev eq)))⟩
    · obtain ⟨l,value⟩ := ap_divide w rc rC nc
      have rl := ad_axis w value
      exact ⟨l,empty aa AA rl (fun eq => ro_strict w or' (am_trans eq (am_rev (cc nc)))),
        empty bb BB rl (fun eq => ro_strict w er (am_trans eq (am_rev (cc nc)))),
        value,
        empty dd DD rl (fun eq => ro_strict w rt (am_trans (cc nc) (am_rev eq)))⟩
    obtain ⟨l,value⟩ := ap_divide w rd rD nd
    have rl := ad_axis w value
    exact ⟨l,empty aa AA rl (fun eq => ro_strict w ot (am_trans eq (am_rev (dd nd)))),
      empty bb BB rl (fun eq => ro_strict w et (am_trans eq (am_rev (dd nd)))),
      empty cc CC rl (fun eq => ro_strict w rt (am_trans eq (am_rev (dd nd)))),
      value⟩
  obtain ⟨l,la,lb,lc,ld⟩ := ratio
  obtain ⟨sec,power,scaled⟩ := particle_slot_scale w sf.1 sf.2 chart la lb lc ld
  have same := (test _ sec power A B C D scaled).mpr ⟨am_refl,am_refl,am_refl,am_refl⟩
  have gain : SectionRatio Q e o F' G' l := by
    intro x u v fu gv
    obtain ⟨z,fz,lz⟩ := (same x v).mp gv
    exact am_move w lz am_refl (particle_section_single w kc two three sf.1 fz fu) am_refl
  refine ⟨l,gain,?_⟩
  intro p other
  obtain ⟨x,z,fz,nz⟩ := live
  obtain ⟨v,gv⟩ := (particle_span w kc two three sg.1 x).1
  exact particle_action_cancel w nz (other x z v fz gv) (gain x z v fz gv)

/-- Conversely a common multiplier transports every motion response. -/
theorem particle_line_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (ratio : SectionRatio Q e o F' G' l) (weight : AxisWeight Q e o K L n F') :
    AxisWeight Q e o K L n G' := by
  intro R' kr lr fix s phase
  obtain ⟨h,pow,gain⟩ := weight R' kr lr fix s phase
  refine ⟨h,pow,?_⟩
  intro x y a b xy ga gb
  obtain ⟨p,fp⟩ := (particle_span w kc two three sf x).1
  obtain ⟨q,fq⟩ := (particle_span w kc two three sf y).1
  have lp := ratio x p a fp ga
  obtain ⟨u,lh,_⟩ := am_total w (ad_axis w lp) h
  exact particle_reassociate w (aq_comm w lh (rpow_axis w pow)) lp
    (am_compose w lh (gain x y p q xy fp fq) (ratio y q b fq gb))

#print axioms particle_line_ratio
#print axioms particle_line_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
