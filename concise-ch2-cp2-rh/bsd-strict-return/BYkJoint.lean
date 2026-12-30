import BYkDepth
import BYkTrial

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

theorem byk_shrink (w : rw_marked Q e o f M D P)
    (pre : BYkPrefix Q e o b G x y) (lb : Within Q e o l b) :
    BYkPrefix Q e o l G x y :=
  ⟨fun p t hp pl => pre.1 p t hp (within_trans w pl lb),
    fun h R W ht nt coeff alt out split n a hn nn nl =>
      pre.2 h R W ht nt coeff alt out split n a hn nn (within_trans w nl lb)⟩

/-- The extension, cell readings, prefix and depth tests use one point and mask.
    The row tested over all replacements stays fixed in both comparisons. -/
def BYkJoint (Q : X → X → Prop) (e o A B h j : X) (C : X → Prop) (F G : X → X → Prop) (x : X) : Prop :=
  (∀ l, rc_count Q e o l → ∃ z v t, BUPoint Q e o A B z v ∧ ¬ Whole Q e o v ∧
    BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z ∧ ¬ BUSpan Q e o A B C z x ∧
    BVPick Q e o A B j (BUSpan Q e o A B C z) (BVInsert Q F z v) ∧
    rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BYjObserved Q e o A B h t F G z v ∧
    BYkPrefix Q e o l G z v ∧ BYkDepth Q e o A B h j G (BYjMark Q e o t z v)) ∧
  ∀ R, BOData Q e o R →
    (BYkTrial Q e o A B C x G R (BCrSmall Q e o) ↔ BOAgree Q e o (BODiv Q e o G) R) ∧
    (BYkTrial Q e o A B C x G R (BOThin Q e o) ↔
      BOAgree Q e o (BODiv Q e o G) R ∧ BOFades Q e o (BUCoeff Q e o A B h) j)

theorem byk_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (pick : BVPick Q e o A B i C F) (live : BULive Q e o A B x) (free : BUFree Q e o A B C x) :
    BYkJoint Q e o A B h j C F G x := by
  refine ⟨?_, fun R => byk_trial w hA hB mask nh path ij pick live free⟩
  intro l hl
  obtain ⟨_,⟨n,two,prime,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨b,hb,after⟩ := bb_middle_after w hl prime.1
  obtain ⟨lb,nb,_⟩ := after b (bo_inside w)
  obtain ⟨z,v,pt,nv,xz,fz,no,pre⟩ := byk_prefix w hA hB mask nh path (bu_closed w (bv_forget w pick).1).2 live free hb
  obtain ⟨next,t,ht,nt,obs⟩ := byj_picked w hA hB mask nh path ij pick pt fz
  exact ⟨z,v,t,pt,nv,xz,fz,no,next,ht,nt,obs,byk_shrink w pre lb,
    byk_depth w hA hB mask nh path ij two (byk_shrink w pre nb) ht nt obs.2.1⟩

#print axioms byk_shrink
#print axioms BYkJoint
#print axioms byk_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
