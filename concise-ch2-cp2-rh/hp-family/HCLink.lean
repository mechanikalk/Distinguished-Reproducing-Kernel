import HCGram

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

/-- The test at each shared value is the previous positive match.
    No equality of full-column pairings or action is assumed. -/
def HCTrial (Q : X → X → Prop) (e o : X)
    {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X)))
    {β : Type} (F' : (β → X → Prop) → X → Prop)
    (R' : (β → X) → (β → X) → Prop) (N' : (X × (β → X)) × (X × (β → X)))
    (S : X → Prop) (U : (X × (α → X)) × (X × (α → X))) (U' : (X × (β → X)) × (X × (β → X))) : Prop :=
    ∀ h, S h → ∀ x y c, HCAt Q e o F R N U h x → HCAt Q e o F' R' N' U' h y →
      HBPositive Q e o (HBGram Q e o F R N h) (HBGram Q e o F' R' N' h) c →
        am_mul Q e o c x y

def HCLink (Q : X → X → Prop) (e o : X)
    {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X)))
    {β : Type} (F' : (β → X → Prop) → X → Prop)
    (R' : (β → X) → (β → X) → Prop) (N' : (X × (β → X)) × (X × (β → X)))
    (S : X → Prop) (U : (X × (α → X)) × (X × (α → X))) (U' : (X × (β → X)) × (X × (β → X))) : Prop :=
  HCSpan Q e o F R N S U ∧ HCSpan Q e o F' R' N' S U' ∧
    HCTrial Q e o F R N F' R' N' S U U'

theorem hc_view (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (sh : S h) :
    ∃ r, HBView Q e o h r (HBGram Q e o F R N h) := by
  obtain ⟨idx,_,seed,_,_,_,present⟩ := one
  obtain ⟨U,V,ev⟩ := present h sh
  obtain ⟨_,uu,nu⟩ := ev.2.1
  obtain ⟨W,part⟩ := hw_part w idx (ho_valid seed) (ho_valid ev.1.1.1) uu nu
  obtain ⟨r,wn⟩ := ht_pair_total w idx part.1 (ho_valid seed)
  exact ⟨r,α,I,F,R,N,U,V,W,idx,seed,ev,part,wn,rfl⟩

theorem hc_gain (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G) (sh : S h) :
    ∃ c, HBPositive Q e o (HBGram Q e o F R N h) (HBGram Q e o F' R' N' h) c ∧
      ∀ d, HBPositive Q e o (HBGram Q e o F R N h) (HBGram Q e o F' R' N' h) d →
        SameRow Q c d := by
  obtain ⟨_,left⟩ := hc_view w one sh
  obtain ⟨_,right⟩ := hc_view w two sh
  obtain ⟨c,pos⟩ := hb_root w left right
  exact ⟨c,pos,fun _ => hb_single w left right pos⟩

/-- Existential line matches can be realized together, without
    choosing a function of the signed values. -/
theorem hc_forward (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G)
    (span : HCSpan Q e o F R N S U) : ∃ U', HCLink Q e o F R N F' R' N' S U U' := by
  let readings := fun h y => ∃ x c, HCAt Q e o F R N U h x ∧
    HBPositive Q e o (HBGram Q e o F R N h) (HBGram Q e o F' R' N' h) c ∧ am_mul Q e o c x y
  have each : ∀ h, S h → ∃ y, readings h y ∧ Aligned Q e y := by
    intro h sh
    obtain ⟨x,read,rx⟩ := hc_get w one span.1 sh
    obtain ⟨c,pos,_⟩ := hc_gain w one two sh
    obtain ⟨y,ry,cx⟩ := pos.2.1 x rx
    exact ⟨y,⟨x,c,read,pos,cx⟩,ry⟩
  have single : ∀ h, S h → ∀ x y, readings h x → readings h y → SameRow Q x y := by
    rintro h sh _ _ ⟨_,_,a,p,cx⟩ ⟨_,_,b,q,dy⟩
    obtain ⟨_,left⟩ := hc_view w one sh
    obtain ⟨_,right⟩ := hc_view w two sh
    exact am_congr w cx dy (hb_single w left right p q)
      (hc_single w one.1 (ho_valid span.1.1) a b)
  obtain ⟨U',other,_,hit⟩ := hc_build w two each single
  refine ⟨U',span,other,?_⟩
  intro h sh x y c first second pos
  obtain ⟨t,rt,cx⟩ := pos.2.1 x (hc_axis w one.1 first)
  have atT := hit h sh t ⟨x,c,first,pos,cx⟩ rt
  exact am_move w cx am_refl am_refl (hc_single w two.1 (ho_valid other.1.1) atT second)

theorem hc_determined (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G)
    (first : HCLink Q e o F R N F' R' N' S U U') (other : HCLink Q e o F R N F' R' N' S U V') : HKSame Q e o I' U' V' := by
  apply hc_unique w two first.2.1 other.2.1
  intro h sh
  obtain ⟨c,pos,_⟩ := hc_gain w one two sh
  obtain ⟨x,read,_⟩ := hc_get w one first.1.1 sh
  obtain ⟨y,left,_⟩ := hc_get w two first.2.1.1 sh
  obtain ⟨z,right,_⟩ := hc_get w two other.2.1.1 sh
  exact ⟨y,z,left,right,am_congr w (first.2.2 h sh _ _ _ read left pos)
    (other.2.2 h sh _ _ _ read right pos) am_refl am_refl⟩

theorem hc_back (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G)
    (first : HCLink Q e o F R N F' R' N' S U U') : HCLink Q e o F' R' N' F R N S U' U := by
  refine ⟨first.2.1,first.1,?_⟩
  intro h sh y x d atY atX back
  obtain ⟨_,left⟩ := hc_view w one sh
  obtain ⟨_,right⟩ := hc_view w two sh
  obtain ⟨c,pos⟩ := hb_root w left right
  have dc := hb_inverse w right left back pos
  have cx := first.2.2 h sh x y c atX atY pos
  obtain ⟨_,dy,_⟩ := am_total w (ad_axis w dc) y
  exact am_move w dy am_refl am_refl (am_rev (am_assoc w dc cx am_one_left dy))

theorem hc_path (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) (two : HCFrame Q e o I' F' R' N' S G) (three : HCFrame Q e o I'' F'' R'' N'' S G)
    (first : HCLink Q e o F R N F' R' N' S U U') (next : HCLink Q e o F' R' N' F'' R'' N'' S U' U'') :
    HCLink Q e o F R N F'' R'' N'' S U U'' := by
  refine ⟨first.1,next.2.1,?_⟩
  intro h sh x z l atX atZ direct
  obtain ⟨_,left⟩ := hc_view w one sh
  obtain ⟨_,mid⟩ := hc_view w two sh
  obtain ⟨_,right⟩ := hc_view w three sh
  obtain ⟨c,pos⟩ := hb_root w left mid
  obtain ⟨d,after⟩ := hb_root w mid right
  obtain ⟨_,atY,_⟩ := hc_get w two first.2.1.1 sh
  exact am_compose w (aq_comm w (hb_path w left mid right pos after direct)
    (am_star_axis w (ro_self w after.1.1))) (first.2.2 _ sh _ _ _ atX atY pos)
    (next.2.2 _ sh _ _ _ atY atZ after)

#print axioms HCTrial
#print axioms HCLink
#print axioms hc_view
#print axioms hc_gain
#print axioms hc_forward
#print axioms hc_determined
#print axioms hc_back
#print axioms hc_path
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
