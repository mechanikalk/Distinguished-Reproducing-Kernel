import HCBridge

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

variable {β : Type} {I' : β → Prop} {F' : (β → X → Prop) → X → Prop}
variable {R' : (β → X) → (β → X) → Prop}
variable {N' U' V' W' : (X × (β → X)) × (X × (β → X))}
variable {γ : Type} {I'' : γ → Prop} {F'' : (γ → X → Prop) → X → Prop}
variable {R'' : (γ → X) → (γ → X) → Prop}
variable {N'' U'' : (X × (γ → X)) × (X × (γ → X))}

/-- A trial into the target span exists even for a source with a
    nonzero unlisted part. No norm condition has been imposed. -/
theorem hc_try (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G)
    (core : HMCore Q e o F R N U) :
    ∃ U', HCSpan Q e o F' R' N' S U' ∧ HCTrial Q e o F R N F' R' N' S U U' := by
  obtain ⟨W,_,pw,_,_,_,same,_⟩ := hc_project w one core
  obtain ⟨U',_,target,trial⟩ := hc_forward w one two pw
  exact ⟨U',target,fun _ sh _ _ _ read => trial _ sh _ _ _ (same _ sh _ read)⟩

theorem hc_compress (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (core : HMCore Q e o F R N U)
    (target : HCSpan Q e o F' R' N' S U')
    (trial : HCTrial Q e o F R N F' R' N' S U U')
    (pw : HCSpan Q e o F R N S W)
    (same : ∀ h, S h → ∀ x, HCAt Q e o F R N U h x → HCAt Q e o F R N W h x) :
    HCLink Q e o F R N F' R' N' S W U' := by
  refine ⟨pw,target,?_⟩
  intro h sh x y c atW atY pos
  obtain ⟨_,atU,_⟩ := hc_get w one core sh
  exact am_move w (trial _ sh _ _ _ atU atY pos) am_refl
    (hc_single w one.1 (ho_valid pw.1.1) (same _ sh _ atU) atW) am_refl

/-- The exact loss is the diagonal of the residual. If the two original
    norms agree, diagonal and mixed tests identify the source itself. -/
theorem hc_norm (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G)
    (core : HMCore Q e o F R N U)
    (target : HCSpan Q e o F' R' N' S U')
    (trial : HCTrial Q e o F R N F' R' N' S U U')
    (uu : HTPair Q e o F U U x) (vv : HTPair Q e o F' U' U' y) :
    (SameRow Q x y ↔ HCSpan Q e o F R N S U) ∧
    ∃ T t, HZCut Q e o F R N S U T ∧ HTPair Q e o F T T t ∧
      IntrinsicSum Q y t x ∧ ro_real_square Q e o t := by
  have idx := one.1
  obtain ⟨W,T,pw,ct,plus,cut,same,_⟩ := hc_project w one core
  have link := hc_compress w one core target trial pw same
  have rw := ho_valid pw.1.1
  have ru := ho_valid core.1
  have rt := ho_valid ct.1
  obtain ⟨_,ww⟩ := ht_pair_total w idx rw rw
  obtain ⟨_,wu⟩ := ht_pair_total w idx rw ru
  obtain ⟨_,uw⟩ := ht_pair_total w idx ru rw
  obtain ⟨_,wt⟩ := ht_pair_total w idx rw rt
  obtain ⟨_,tw⟩ := ht_pair_total w idx rt rw
  obtain ⟨_,tu⟩ := ht_pair_total w idx rt ru
  obtain ⟨t,tt⟩ := ht_pair_total w idx rt rt
  have off := pw.2 T ct cut.2.2.1 _ wt
  have rev := (aq_star_zero w (ht_pair_star w idx wt tw)).mpr off
  have first := (rc_add_zero w off).mp (hy_right w idx rw rt ru plus rw ww wt wu)
  have second := (rc_add_zero w rev).mp (plus _ rw _ _ _ ww tw uw)
  have last := (rc_add_zero w rev).mp (an_swap w (hy_right w idx rw rt ru plus rt tw tt tu))
  have wy := hc_pair w one two link link ww vv
  refine ⟨⟨?_,?_⟩,T,t,cut,tt,?_,?_⟩
  · intro xy
    have eq := hm_two_tests w idx ww uu wu uw second
      (am_trans xy (am_trans (am_rev wy) first))
    refine ⟨core,?_⟩
    intro Z cz quiet z uz
    obtain ⟨_,wz⟩ := ht_pair_total w idx rw (ho_valid cz.1)
    exact am_trans (am_rev (hk_pair_change w idx eq wz uz)) (pw.2 Z cz quiet _ wz)
  · intro span
    exact hc_pair w one two ⟨span,target,trial⟩ ⟨span,target,trial⟩ uu vv
  · exact (ag_rows w (am_trans (am_rev first) wy) (am_rev last) am_refl).mp
      (plus _ ru _ _ _ wu tu uu)
  obtain ⟨_,_,a,b,ab⟩ := tt
  exact ro_add w (ht_positive w idx a) (ht_positive w idx b) ab

#print axioms hc_try
#print axioms hc_compress
#print axioms hc_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
