import BYcRate
import BYcAlign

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A zero at this depth makes both terms of the filter positive
    in the comparison. The gain numerator is p + 1 + i. -/
theorem byc_fresh (w : rw_marked Q e o f M D P) {f₀ : X} {R₀ : Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hg : rc_count Q e o g)
    (hp : CountPrime Q e o p) (pg : ¬ CountDvd Q e o p g) (prod : am_mul Q e o p g h)
    (path : BORepeat Q e o (BUCoeff Q e o A B g) i G)
    (next : BORepeat Q e o (BUCoeff Q e o A B h) i H)
    (fp : BUCoeff Q e o A B g p f₀) (neg : IntrinsicSum Q f₀ i o)
    (hi : rc_count Q e o i) (hl : rc_count Q e o l) (cov : BACovers Q e o N l)
    (hd : rc_count Q e o d) (hz : Aligned Q e z) (hk : rc_count Q e o k)
    (pp : am_mul Q e o p p a) (ad : am_mul Q e o a d c)
    (pe : IntrinsicSum Q p e q) (qi : IntrinsicSum Q q i r)
    (pz : am_mul Q e o p z u) (rk : am_mul Q e o r k v)
    (old : BYcRate Q e o G l b N d z k R₀) : BYcRate Q e o H l b N c u v R₀ := by
  intro j n x y hj bj cj lim read ux
  have data := (bo_layer w (bu_data w (bu_law w hA hB hg)) path).2
  obtain ⟨s,hs,dj⟩ := cd_mul w hd hj
  obtain ⟨t,ht,ps⟩ := cd_mul w hp.1 hs
  have as' := bhc_assoc w ad dj cj
  have pn := bhc_assoc w pp ps as'
  have st := byc_expand w hp.1 hp.2.1 hs ps
  have tn := byc_expand w hp.1 hp.2.1 ht pn
  have tN := within_trans w tn lim
  have sN := within_trans w st tN
  have hn := count_mul w hp.1 ht pn
  have cover : BACovers Q e o n l := fun i hi ni ij => cov i hi ni (within_trans w ij lim)
  obtain ⟨α,low⟩ := byc_read w data hs hl (fun i hi ni ij => cov i hi ni (within_trans w ij sN))
  obtain ⟨β,mid⟩ := byc_read w data ht hl (fun i hi ni ij => cov i hi ni (within_trans w ij tN))
  obtain ⟨γ,high⟩ := byc_read w data hn hl cover
  obtain ⟨δ,zα,_⟩ := am_total w hz α
  obtain ⟨η,zβ,_⟩ := am_total w hz β
  obtain ⟨θ,zγ,_⟩ := am_total w hz γ
  obtain ⟨j₁,hj₁,pj⟩ := cd_mul w hp.1 hj
  obtain ⟨j₂,hj₂,pj₁⟩ := cd_mul w hp.1 hj₁
  have dj₁ := packet_commute w pj dj ps
  have bj₁ := within_trans w bj (byc_expand w hp.1 hp.2.1 hj pj)
  have bj₂ := within_trans w bj₁ (byc_expand w hp.1 hp.2.1 hj₁ pj₁)
  rcases old j s α δ hj bj dj sN low zα with lo|done
  case inr => exact .inr done
  rcases old j₁ t β η hj₁ bj₁ dj₁ tN mid zβ with mi|done
  case inr => exact .inr done
  rcases old j₂ n γ θ hj₂ bj₂ (packet_commute w pj₁ dj₁ pn) lim high zγ with upper|done
  case inr => exact .inr done
  obtain ⟨P,pγ,_⟩ := am_total w (cd_axis w hp.1) γ
  obtain ⟨I,iβ,_⟩ := am_total w (cd_axis w hi) β
  obtain ⟨X',px,_⟩ := am_total w (cd_axis w hp.1) x
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨S,PI⟩ := plus P I
  have sum := byc_align w hA hB hg hp pg prod path next fp neg hi hs ps pn hl cover
    low mid high read pγ iβ px PI
  obtain ⟨U,pθ,_⟩ := am_total w (cd_axis w hp.1) θ
  obtain ⟨V,iη,_⟩ := am_total w (cd_axis w hi) η
  obtain ⟨W,zS,_⟩ := am_total w hz S
  have UV := ag_distrib w PI (packet_commute w pγ zγ pθ) (packet_commute w iβ zβ iη) zS
  have Wδ := ag_distrib w sum zS zα (bhc_assoc w (aq_comm w pz hz) px ux)
  obtain ⟨a₁,_,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨b₁,_,ik⟩ := cd_mul w hi hk
  obtain ⟨c₁,pi'⟩ := plus p i
  obtain ⟨d₁,_,ck⟩ := cd_mul w (count_add w hp.1 hi pi') hk
  have pc := ad_right w (an_group w) pi' pk ik ck
  have ce := defect_assoc w (an_swap w pi') pe (an_swap w qi)
  exact .inl <| bds_harmonic_add w (bds_harmonic_add w (be_mono w hp.1 upper pk pθ)
    (be_mono w hi mi ik iη) pc UV) lo (ad_right w (an_group w) ce ck am_one_left rk) Wδ

#print axioms byc_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
