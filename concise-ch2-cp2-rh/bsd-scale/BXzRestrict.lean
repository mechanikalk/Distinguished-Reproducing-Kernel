import BXzDelay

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

/-- For any prescribed length the full claim is equivalent to its
    restriction to actual equations whose mask covers that length.
    No bound shared by those equations enters either side. -/
theorem bxz_restrict (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    BUBSD Q e o ↔
      ∀ A B, Whole Q e o A → Whole Q e o B →
        ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BACovers Q e o n h →
          BUClaim Q e o A B h := by
  refine ⟨fun full A B hA hB h mask nh _ => full A B hA hB h mask nh,?_⟩
  intro test A B hA hB h mask nh
  obtain ⟨r,hr,nr,cover⟩ := count_common_multiple w hn
  obtain ⟨a,b,c,d,E,J,ch⟩ := bxz_make w hr nr A B
  obtain ⟨hE,hJ,_,_,g,_,_,_,other,ng,rg,_⟩ := bxz_support w hA hB mask nh ch hr
  exact (bxz_compare w hA hB mask nh ch hr other).2.2.2.mpr
    (test E J hE hJ g other ng (fun j hj nj jn => cd_trans w (cover j hj nj jn) rg))

/-- The turn already supplies an actual free direction at depth one.
    Even inside this one family of presentations the square test
    fails at a prescribed endpoint, chosen before the presentation. -/
def BXzExample (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ p B h, IntrinsicSum Q e e p ∧ hs_cube Q e o p B ∧
    BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧ BUIndependent Q e o o B e ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
      ∃ r a b c d E J g x z y, rc_count Q e o r ∧ BXzScale Q e o o B E J r a b c d ∧
        Whole Q e o E ∧ Whole Q e o J ∧ BUMask Q e o E J g ∧ ¬ SameRow Q g o ∧
        BXzAgreement Q e o o B h E J g r ∧ BUIndependent Q e o E J e ∧
        BOTotal Q e o (BODiv Q e o (BUCoeff Q e o E J g)) n x ∧
        am_mul Q e o n n z ∧ am_mul Q e o p x y ∧ IntrinsicSum Q z n y ∧ ¬ Box Q e o y z

theorem bxz_example (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : BXzExample Q e o := by
  have poles := bpo_result w kc lc
  obtain ⟨i,turn⟩ := poles.2.1
  obtain ⟨p,_,B,_,_,_,_,h,two,prime,_,_,_,cube,_,_,_,_,_,_,_,first,mask,nh,_⟩ :=
    poles.2.2.1 i turn
  refine ⟨p,B,h,two,cube,mask,nh,first,?_⟩
  intro n hn nn
  obtain ⟨r,a,b,c,d,E,J,g,hr,ch,hE,hJ,other,ng,same,all⟩ :=
    bxz_delay w (.inl (rc_null am_refl)) (bp_whole_cube w (.inl prime.1) cube) mask nh two hn
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have path : BORepeat Q e o (BUCoeff Q e o E J g) e (BODiv Q e o (BUCoeff Q e o E J g)) :=
    bo_more (bo_begin am_refl) step
  obtain ⟨exactAt,late⟩ := all n hn nn (bo_inside w)
  obtain ⟨x,z,y,read,sq,py,_⟩ := late e _ path (am_one_live w)
  exact ⟨r,a,b,c,d,E,J,g,x,z,y,hr,ch,hE,hJ,other,ng,same,(same.2.2.1 e).1.mp first,
    read,sq,py,exactAt x z y read sq py⟩

#print axioms bxz_restrict
#print axioms BXzExample
#print axioms bxz_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
