import BZfWindow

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

/-- The upper endpoint can be arbitrarily large. Then ONE presentation
    with a free direction works throughout the finite interval, for all
    the indicated multipliers. Its mask is chosen after the endpoint. -/
def BZfChallenge (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ i B h, IntrinsicSum Q e e i ∧ hs_cube Q e o i B ∧
    BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧ BUIndependent Q e o o B e ∧
    ∀ r b m j k, rc_count Q e o r → ¬ SameRow Q r o → rc_count Q e o b →
      rc_count Q e o m → ¬ SameRow Q m o → Within Q e o i m →
      IntrinsicSum Q m e j → IntrinsicSum Q j e k →
      ∃ p s E J g, CountPrime Q e o p ∧ Smaller Q e o b p ∧ Within Q e o k p ∧
        BSpAvoid Q e o r p ∧ Whole Q e o E ∧ Whole Q e o J ∧
        BUMask Q e o E J g ∧ ¬ SameRow Q g o ∧ BACovers Q e o p g ∧
        BXzAgreement Q e o o B h E J g s ∧ BUIndependent Q e o E J e ∧
        BZfWindow Q e o E J g r m p i ∧
        ∀ n a d l t, CountPrime Q e o n → Within Q e o n p → BSpAvoid Q e o t n →
          rc_count Q e o a → ¬ SameRow Q a o → Within Q e o i a →
          IntrinsicSum Q a e d → IntrinsicSum Q d e l → Within Q e o l n →
            BZfWindow Q e o E J g t a n i

theorem bzf_challenge (w : rw_marked Q e o f M D P)
    (base : BXzExample Q e o) : BZfChallenge Q e o := by
  obtain ⟨i,B,h,two,cube,mask,nh,free,_⟩ := base
  have hA : Whole Q e o o := .inl (rc_null am_refl)
  have hB := bp_whole_cube w (.inl (rc_succ (count_one w) two)) cube
  refine ⟨i,B,h,two,cube,mask,nh,free,?_⟩
  intro r b m j k hr nr hb hm nm im mj jk
  have hk := rc_succ (rc_succ hm mj) jk
  obtain ⟨p,_,hp,_,bp,⟨x,hx,_,kx⟩,pr⟩ := bv_witness w
    (bv_join w (bce_after w hb) (bv_join w (bce_after w hk) (bv_keep hr nr)))
  have kp : Within Q e o k p := ⟨x,hx,kx⟩
  have avoid : BSpAvoid Q e o r p := fun q hq qp qr =>
    pr (cd_move w qr (bhc_prime w hq hp qp) am_refl)
  obtain ⟨s,hs,ns,all⟩ := count_common_multiple w hp.1
  obtain ⟨a,c,d,f',E,J,ch⟩ := bxz_make w hs ns o B
  obtain ⟨hE,hJ,_,_,g,_,_,_,other,ng,sg,_⟩ := bxz_support w hA hB mask nh ch hs
  have agree := bxz_compare w hA hB mask nh ch hs other
  have cover : BACovers Q e o p g := fun n hn nn np => cd_trans w (all n hn nn np) sg
  refine ⟨p,s,E,J,g,hp,bp,kp,avoid,hE,hJ,other,ng,cover,agree,(agree.2.2.1 e).1.mp free,
    bzf_window w hE hJ other hp avoid cover two hm nm im mj jk kp,?_⟩
  intro n u v l t hn np skip hu nu iu uv vl ln
  exact bzf_window w hE hJ other hn skip
    (fun a ha na an' => cover a ha na (within_trans w an' np)) two hu nu iu uv vl ln

#print axioms BZfChallenge
#print axioms bzf_challenge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
