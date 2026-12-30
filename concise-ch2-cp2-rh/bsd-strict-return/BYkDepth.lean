import BYkPrefix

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

/-- When the trial is an actual pass, the same fixed mark decides
    its depth. The second test also requires the original fading. -/
def BYkDepth (Q : X → X → Prop) (e o A B h j : X) (G F : X → X → Prop) : Prop :=
  ∀ l R, BORepeat Q e o (BUCoeff Q e o A B h) l R →
    ((∃ W, BOData Q e o W ∧ BYkSplit Q e o G F R W ∧ BCrSmall Q e o W) ↔ SameRow Q j l) ∧
    ((∃ W, BOData Q e o W ∧ BYkSplit Q e o G F R W ∧ BOThin Q e o W) ↔
      SameRow Q j l ∧ BOFades Q e o (BUCoeff Q e o A B h) j)

theorem byk_depth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (two : IntrinsicSum Q e e n) (pre : BYkPrefix Q e o n G x y)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (coeff : BOData Q e o (BYjMark Q e o t x y)) :
    BYkDepth Q e o A B h j G (BYjMark Q e o t x y) := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have next := bo_repeat_data w data
  have more := bo_more path ij
  have small := byk_first w hA hB mask nh more
  have refl : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl
  have fades : BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOThin Q e o (BODiv Q e o G) :=
    bo_replace w src src refl more am_refl
  obtain ⟨_,⟨r,ee,prime,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have rn := (an_group w).single ee two
  have rn' : Within Q e o r n := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr rn⟩
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have blank : BUCoeff Q e o A B h r o := bu_at w prime
    (.inl ⟨cut,am_refl⟩) (am_null w)
  obtain ⟨_,a,na,aj⟩ := bo_index w ee unit blank more
  intro l R row
  have alt := (bo_layer w src row).2
  obtain ⟨_,b,nb,bl⟩ := bo_index w ee unit blank row
  have force : ∀ W, BOData Q e o W → BYkSplit Q e o G (BYjMark Q e o t x y) R W →
      BCrSmall Q e o W → SameRow Q j l := by
    intro W out split fit
    have ab := (pre.2 t R W ht nt coeff alt out split r a prime.1 prime.2.1 rn' na).2 fit b nb
    exact am_trans (am_rev aj) (am_trans ab bl)
  have ret := fun jl => byk_output w data coeff alt ((bo_layers w src src more row jl).mpr refl)
  refine ⟨⟨fun ⟨W,out,split,fit⟩ => force W out split fit,fun jl => ⟨_,next,(ret jl).1,small⟩⟩,?_⟩
  constructor
  · rintro ⟨W,out,split,thin⟩
    have jl := force W out split (bcr_start w out thin)
    exact ⟨jl,fades.mpr (bds_agree w out next ((ret jl).2 W split) thin)⟩
  rintro ⟨jl,fade⟩
  exact ⟨_,next,(ret jl).1,fades.mp fade⟩

#print axioms BYkDepth
#print axioms byk_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
