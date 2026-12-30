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

/-- Hold R fixed over all strict replacements. The prime exclusion,
    output and its cutoffs may vary with the chosen point. -/
def BYkTrial (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (x : X)
    (G R : X → X → Prop) (test : (X → X → Prop) → Prop) : Prop :=
  ∀ z v, BUPoint Q e o A B z v → BUSpan Q e o A B C x z →
    ¬ C z → ¬ BUSpan Q e o A B C z x →
    ∃ t W, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BOData Q e o (BYjMark Q e o t z v) ∧
      BOData Q e o W ∧ BYkSplit Q e o G (BYjMark Q e o t z v) R W ∧ test W

/-- No assumption on the size, support, unit or multiplicativity of
    the proposed signed row. Test it against each strict replacement. -/
theorem byk_trial (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (pick : BVPick Q e o A B i C F) (live : BULive Q e o A B x) (free : BUFree Q e o A B C x)
    (alt : BOData Q e o R) :
    (BYkTrial Q e o A B C x G R (BCrSmall Q e o) ↔ BOAgree Q e o (BODiv Q e o G) R) ∧
    (BYkTrial Q e o A B C x G R (BOThin Q e o) ↔
      BOAgree Q e o (BODiv Q e o G) R ∧ BOFades Q e o (BUCoeff Q e o A B h) j) := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have next := bo_repeat_data w data
  have old := (bu_closed w (bv_forget w pick).1).2
  have small := byk_first w hA hB mask nh (bo_more path ij)
  have fades : BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOThin Q e o (BODiv Q e o G) :=
    bo_replace w src src (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl) (bo_more path ij) am_refl
  have give : ∀ test : (X → X → Prop) → Prop, BOAgree Q e o (BODiv Q e o G) R →
      test (BODiv Q e o G) → BYkTrial Q e o A B C x G R test := by
    intro test eq pass z v pt xz nz _
    obtain ⟨_,t,ht,nt,obs⟩ := byj_picked w hA hB mask nh path ij pick pt (bu_replace free xz nz)
    have coeff := obs.2.1
    exact ⟨t,_,ht,nt,coeff,next,(byk_output w data coeff alt eq).1,pass⟩
  have force : BYkTrial Q e o A B C x G R (BCrSmall Q e o) → BOAgree Q e o (BODiv Q e o G) R := by
    intro test d a b hd nd da db
    obtain ⟨z,v,pt,_,xz,fz,back,pre⟩ := byk_prefix w hA hB mask nh path old live free hd
    obtain ⟨t,W,ht,nt,coeff,out,split,ok⟩ := test z v pt xz fz.1 back
    exact (pre.2 t R W ht nt coeff alt out split d a hd nd (bo_inside w) da).2 ok b db
  refine ⟨⟨force,fun eq => give _ eq small⟩,?_,fun h' => give _ h'.1 (fades.mp h'.2)⟩
  intro test
  have eq := force (by
    intro z v pt xz nz back
    obtain ⟨t,W,ht,nt,coeff,out,split,ok⟩ := test z v pt xz nz back
    exact ⟨t,W,ht,nt,coeff,out,split,bcr_start w out ok⟩)
  obtain ⟨z,v,pt,_,xz,fz,back,_⟩ := byk_prefix w hA hB mask nh path old live free (count_one w)
  obtain ⟨t,W,_,_,coeff,out,split,ok⟩ := test z v pt xz fz.1 back
  exact ⟨eq,fades.mpr (bds_agree w out next ((byk_output w data coeff alt eq).2 W split) ok)⟩

#print axioms BYkTrial
#print axioms byk_trial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
