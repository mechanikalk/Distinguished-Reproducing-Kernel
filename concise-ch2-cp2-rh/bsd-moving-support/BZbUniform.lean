import BZbSmall
import BZbLarge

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

theorem bzb_fixed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (hg : rc_count Q e o g) : BZbFixed Q e o G g := by
  refine rc_induct hg (BZbFixed Q e o G) (fun _ jo => bzb_base w hA hB mask path jo) ?_
  intro i j hi old ij t m ht nt hm nm
  obtain ⟨N,b,hN,hb,large⟩ := bzb_above w hA hB mask path nh old ht nt hm nm
  obtain ⟨c,hc,small⟩ := bzb_small w old ht nt hm nm hN
  obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  refine ⟨d,count_add w hb hc bc,?_⟩
  intro y z len ty
  obtain ⟨p,a,hp,short,py⟩ := bzb_peel w hi ij len
  rcases bds_bound w (.inl hp.1) hN with high|low
  · have bd : Within Q e o b d := ⟨c,hc,bc⟩
    exact bzb_relax w bd bd (large p hp high a y z short py ty)
  have cd : Within Q e o c d := ⟨b,hb,an_swap w bc⟩
  exact bzb_relax w cd cd (small p hp low a y z short py ty)

/-- All supports obtained in at most g motions. A single bound covers all
    endpoint-dependent choices of the primes, including repetitions. -/
def BZbUniform (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (t g : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ ∀ j, rc_count Q e o j → Within Q e o j g → BZbAt Q e o G j t m b

theorem bzb_uniform (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) : BZbUniform Q e o G t g := by
  intro m hm nm
  refine rc_induct hg (fun l => ∃ b, rc_count Q e o b ∧
    ∀ j, rc_count Q e o j → Within Q e o j l → BZbAt Q e o G j t m b) ?_ ?_
  · intro l lo
    obtain ⟨b,hb,fixed⟩ := bzb_base w hA hB mask path lo t m ht nt hm nm
    refine ⟨b,hb,?_⟩
    rintro j hj ⟨v,hv,jv⟩ a z len ta
    have jo := (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl lo).mp jv)).1
    exact fixed a z (tally_move w len am_refl (am_trans jo (am_rev lo))) ta
  rintro l q hl ⟨b,hb,old⟩ lq
  obtain ⟨c,hc,fixed⟩ := bzb_fixed w hA hB mask path nh (rc_succ hl lq) t m ht nt hm nm
  obtain ⟨s,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  refine ⟨s,count_add w hb hc bc,?_⟩
  intro j hj jq a z len ta
  rcases hs_row_cases w j q with eq|ne
  · have cs : Within Q e o c s := ⟨b,hb,an_swap w bc⟩
    exact bzb_relax w cs cs (fixed a z (tally_move w len am_refl eq) ta)
  have bs : Within Q e o b s := ⟨c,hc,bc⟩
  exact bzb_relax w bs bs (old j hj (bqh_back w lq jq ne) a z len ta)

#print axioms bzb_fixed
#print axioms BZbUniform
#print axioms bzb_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
