import ParticleProbeScale
import ParticleProbeSplit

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

/-- Before the common scalar has been specified, determine what
    each coefficient can contribute to its census. -/
theorem particle_probe_decide (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tl : am_mul Q e o t l g) (tp : am_mul Q e o t p r)
    (kr : TableAction K R') (ks : TableAction K S')
    (diff : ¬ SameRow Q g r)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ax : A' x e) (bx : B' x e)
    (ar : TraceGain Q e o R' S' A' g) (br : TraceGain Q e o R' S' B' r)
    (rd : Aligned Q e d) (rh : Aligned Q e h) (pc : PowerSpace Q e o K r C')
    (eq : Equivalent C' (SectionAdd Q (SectionScale Q e o d A') (SectionScale Q e o h B'))) :
    (∀ q, CensusGain Q e o K R' S' C' q →
      (SameRow Q q l ∨ SameRow Q d o) ∧ (SameRow Q q p ∨ SameRow Q h o)) ∧
    (∀ q, SameRow Q q l → SameRow Q h o → CensusGain Q e o K R' S' C' q) ∧
    (∀ q, SameRow Q q p → SameRow Q d o → CensusGain Q e o K R' S' C' q) := by
  have space := particle_power_space w kc lp r
  have pd := space.2.1.1 d _ rd pa
  have ph := space.2.1.1 h _ rh pb
  have left := particle_probe_scale (d:=d) w ar
  have right := particle_probe_scale (d:=h) w br
  obtain ⟨lo,hi⟩ := particle_probe_split w kc two three kr ks diff pc pd ph eq left right
  have low := lo.trans (particle_probe_zero w kc two three pb bx rh)
  have high := hi.trans (particle_probe_zero w kc two three pa ax rd)
  refine ⟨?_,fun q ql ho => particle_probe_count w two three pc
    (am_move w tl am_refl (am_rev ql) am_refl) (low.mpr ho),
    fun q qp blank => particle_probe_count w two three pc
    (am_move w tp am_refl (am_rev qp) am_refl) (high.mpr blank)⟩
  intro q read
  have cr := rc_succ (count_one w) two
  have order : SectionOrder Q e o K r := ⟨A',pa.1,⟨x,e,ax,am_one_live w⟩,pa.2⟩
  obtain ⟨Z',_,pz,zero⟩ := particle_space_blank w kc two three space pc cr
  rcases particle_space_test w kc two three four order pc pz zero with live|blank
  · obtain ⟨u,tq,resp⟩ := (particle_third_census w kc two three pc live).mp read
    obtain ⟨y,v,yv,nv⟩ := live
    have nt := roc_live w cr three
    rcases particle_trace_choice w kc two three kr ks diff pc.1 pd.1 ph.1 eq left right resp yv nv with ug|ur
    · exact ⟨.inl ((am_cancel w nt tq tl).mpr ug),.inr (low.mp (particle_trace_row w resp (am_rev ug)))⟩
    exact ⟨.inr (high.mp (particle_trace_row w resp (am_rev ur))),.inl ((am_cancel w nt tq tp).mpr ur)⟩
  have empty : ∀ x z, C' x z → SameRow Q z o :=
    fun x z xz => particle_section_single w kc two three pz.1 ((blank x z).mp xz) (zero x)
  have any : ∀ u, Aligned Q e u → TraceGain Q e o R' S' C' u := by
    intro u ru x y z a b c s _ _ xa yb zc bc
    have so := am_trans (am_rev ((rc_add_zero w (empty z c zc)).mp bc)) (empty y b yb)
    exact am_move w (am_zero_right w ru) am_refl (am_rev (empty x a xa)) (am_rev so)
  exact ⟨.inr (high.mp (any r (an_sum_axis w am_unit am_unit two))),
    .inr (low.mp (any g (an_axis w neg).1))⟩

#print axioms particle_probe_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
