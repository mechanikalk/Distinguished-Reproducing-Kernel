import BZbUniform
import BZbSplit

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

/-- For each precision use a common cutoff for every permitted support. -/
def BZbEvery (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r g : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∀ j a z v, rc_count Q e o j → Within Q e o j g → CountLength Q e o a j →
        am_mul Q e o r a z →
        BOTotal Q e o (BFsKeep Q o (fun d => ¬ BFsInside Q e o z d) G) n v →
        BEBox Q e o m e n v

/-- The choice can even be made after seeing the precision and endpoint. -/
def BZbSome (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r g : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∃ j a z v, rc_count Q e o j ∧ Within Q e o j g ∧ CountLength Q e o a j ∧
        am_mul Q e o r a z ∧
        BOTotal Q e o (BFsKeep Q o (fun d => ¬ BFsInside Q e o z d) G) n v ∧
        BEBox Q e o m e n v

theorem bzb_outside (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (hg : rc_count Q e o g) (uniform : BZbUniform Q e o G r g) :
    (BOThin Q e o G ↔ BZbEvery Q e o G r g) ∧ (BOThin Q e o G ↔ BZbSome Q e o G r g) := by
  have double : ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ IntrinsicSum Q m m k := by
    intro m hm nm
    obtain ⟨k,mm⟩ := (an_group w).reversible.toProbeSum.total m m
    have pos := roc_nonnegative w hm
    exact ⟨k,count_add w hm hm mm,fun ko => nm (ro_proper w pos pos
      ((ag_rows w am_refl am_refl ko).mp mm)).1,mm⟩
  have first : BOThin Q e o G → BZbEvery Q e o G r g := by
    intro thin m hm nm
    obtain ⟨k,hk,nk,mm⟩ := double m hm nm
    obtain ⟨b,hb,small⟩ := uniform k hk nk
    obtain ⟨c,hc,all⟩ := (be_after w).mp thin k hk nk
    obtain ⟨s,bc⟩ := (an_group w).reversible.toProbeSum.total b c
    refine ⟨s,count_add w hb hc bc,?_⟩
    intro n hn nn sn j a z v hj jg len ra rest
    have split := bzb_split w data (count_mul w hr (tally_input w len).1 ra) hn
    obtain ⟨x,u,_,full,part,_⟩ := split.1
    have bound := (small j hj jg a z len ra n u hn nn part).2 (within_trans w ⟨c,hc,bc⟩ sn)
    exact ((split.2 x u v full part rest).2 m k hm mm bound).1
      (all n x hn nn (within_trans w ⟨b,hb,an_swap w bc⟩ sn) full)
  have second : BZbEvery Q e o G r g → BZbSome Q e o G r g := by
    intro every m hm nm
    obtain ⟨b,hb,all⟩ := every m hm nm
    refine ⟨b,hb,?_⟩
    intro n hn nn bn
    obtain ⟨_,_,v,_,_,rest⟩ := (bzb_split w data hr hn).1
    have og : Within Q e o o g := ⟨g,hg,((an_group w).reversible.toProbeSum.zero (ra_origin w) g).1⟩
    have len : CountLength Q e o e o := tally_start am_refl am_refl
    have ra := am_one_right w (cd_axis w hr)
    exact ⟨o,e,r,v,rc_null am_refl,og,len,ra,rest,all n hn nn bn o e r v (rc_null am_refl) og len ra rest⟩
  have third : BZbSome Q e o G r g → BOThin Q e o G := by
    intro some
    apply (be_after w).mpr
    intro m hm nm
    obtain ⟨k,hk,nk,mm⟩ := double m hm nm
    obtain ⟨b,hb,small⟩ := uniform k hk nk
    obtain ⟨c,hc,choose⟩ := some k hk nk
    obtain ⟨s,bc⟩ := (an_group w).reversible.toProbeSum.total b c
    refine ⟨s,count_add w hb hc bc,?_⟩
    intro n x hn nn sn full
    obtain ⟨j,a,z,v,hj,jg,len,ra,rest,ok⟩ := choose n hn nn (within_trans w ⟨b,hb,an_swap w bc⟩ sn)
    have split := bzb_split w data (count_mul w hr (tally_input w len).1 ra) hn
    obtain ⟨_,u,_,_,part,_⟩ := split.1
    have bound := (small j hj jg a z len ra n u hn nn part).2 (within_trans w ⟨c,hc,bc⟩ sn)
    exact ((split.2 x u v full part rest).2 m k hm mm bound).2 ok
  exact ⟨⟨first,fun h' => third (second h')⟩,⟨fun h' => second (first h'),third⟩⟩

#print axioms BZbEvery
#print axioms BZbSome
#print axioms bzb_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
