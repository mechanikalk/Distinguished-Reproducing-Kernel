import HCSum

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

theorem hc_get (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (core : HMCore Q e o F R N U) (sh : S h) :
    ∃ x, HCAt Q e o F R N U h x ∧ Aligned Q e x := by
  obtain ⟨_,_,ev⟩ := one.2.2.2.2.2.2 h sh
  obtain ⟨x,read⟩ := hc_at w one.1 one.2.2.1 ev core
  exact ⟨x,read,hc_axis w one.1 read⟩

/-- Subtract two columns with equal listed readings. Every listed mode
    misses the difference, including every choice of representative. -/
theorem hc_subtract (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (cu : HMCore Q e o F R N U) (cv : HMCore Q e o F R N V)
    (agree : ∀ h, S h → ∃ x y, HCAt Q e o F R N U h x ∧ HCAt Q e o F R N V h y ∧ SameRow Q x y) :
    ∃ Y, HMCore Q e o F R N Y ∧ HYPlus Q e o F U Y V ∧ HZQuiet Q e o F R N S Y := by
  obtain ⟨idx,choose,seed,total,_⟩ := one
  have ru := ho_valid cu.1
  have rv := ho_valid cv.1
  obtain ⟨Y,_,keep,diff⟩ := hz_difference w idx choose cv.1 cu
  refine ⟨Y,keep cv,diff,?_⟩
  intro h sh B C ev t yb
  have rb := ho_valid ev.1.1.1
  obtain ⟨_,bn⟩ := ht_pair_total w idx rb (ho_valid seed)
  have line := ((hb_eigen w idx total seed ev bn).mpr ⟨C,ev⟩).1
  obtain ⟨_,_,⟨A₀,left,l⟩,⟨A₁,right,r⟩,xy⟩ := agree h sh
  obtain ⟨_,ab⟩ := ht_pair_total w idx (ho_valid left.1.1) rb
  obtain ⟨_,cb⟩ := ht_pair_total w idx (ho_valid right.1.1) rb
  refine hz_cancel w idx ru rv diff rb ?_ yb
  intro a b ub vb
  exact am_trans (am_rev (l _ _ line _ _ ab ub)) (am_trans
    (hk_pair_change w idx (hb_unique w idx seed ev left right xy) ab cb)
    (r _ _ line _ _ cb vb))

theorem hc_unique (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (left : HCSpan Q e o F R N S U) (right : HCSpan Q e o F R N S V)
    (agree : ∀ h, S h → ∃ x y, HCAt Q e o F R N U h x ∧ HCAt Q e o F R N V h y ∧ SameRow Q x y) :
    HKSame Q e o I U V := by
  have idx := one.1
  obtain ⟨Y,cy,plus,off⟩ := hc_subtract w one left.1 right.1 agree
  have ru := ho_valid left.1.1
  have rv := ho_valid right.1.1
  have ry := ho_valid cy.1
  obtain ⟨_,uu⟩ := ht_pair_total w idx ru ru
  obtain ⟨_,vv⟩ := ht_pair_total w idx rv rv
  obtain ⟨_,uv⟩ := ht_pair_total w idx ru rv
  obtain ⟨_,vu⟩ := ht_pair_total w idx rv ru
  obtain ⟨_,uy⟩ := ht_pair_total w idx ru ry
  obtain ⟨_,yu⟩ := ht_pair_total w idx ry ru
  obtain ⟨_,vy⟩ := ht_pair_total w idx rv ry
  obtain ⟨_,yv⟩ := ht_pair_total w idx ry rv
  have l := (aq_star_zero w (ht_pair_star w idx uy yu)).mpr (left.2 Y cy off _ uy)
  have r := (aq_star_zero w (ht_pair_star w idx vy yv)).mpr (right.2 Y cy off _ vy)
  exact hm_two_tests w idx uu vv uv vu
    ((rc_add_zero w l).mp (plus _ ru _ _ _ uu yu vu))
    (am_rev ((rc_add_zero w r).mp (plus _ rv _ _ _ uv yv vv)))

/-- The column synthesized from all the line readings has exactly
    the earlier residual as its difference from the input. -/
theorem hc_split (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (core : HMCore Q e o F R N U) :
    ∃ W Y, HCSpan Q e o F R N S W ∧ HCSum Q e o F R N G (HCAt Q e o F R N U) W ∧
      (∀ h, S h → ∀ x, HCAt Q e o F R N U h x → HCAt Q e o F R N W h x) ∧
      HMCore Q e o F R N Y ∧ HYPlus Q e o F W Y U ∧ HZCut Q e o F R N S U Y := by
  have idx := one.1
  obtain ⟨W,span,whole,hit⟩ := hc_build (D₀:=HCAt Q e o F R N U) w one
    (fun _ sh => hc_get w one core sh)
    (fun _ _ _ _ => hc_single w idx (ho_valid core.1))
  have same : ∀ h, S h → ∀ x, HCAt Q e o F R N U h x → HCAt Q e o F R N W h x :=
    fun _ sh _ read => hit _ sh _ read (hc_axis w idx read)
  have agree : ∀ h, S h → ∃ x y, HCAt Q e o F R N W h x ∧ HCAt Q e o F R N U h y ∧ SameRow Q x y := by
    intro h sh
    obtain ⟨x,atU,_⟩ := hc_get w one core sh
    exact ⟨x,x,same h sh x atU,atU,am_refl⟩
  obtain ⟨Y,cy,plus,off⟩ := hc_subtract w one span.1 core agree
  refine ⟨W,Y,span,whole,same,cy,plus,core.1,cy.1,off,?_⟩
  intro Z rz quiet
  refine hz_retain w idx (ho_valid span.1.1) plus (ho_valid rz) ?_
  intro t wz
  exact hc_silent w one whole rz quiet wz

#print axioms hc_get
#print axioms hc_subtract
#print axioms hc_unique
#print axioms hc_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
