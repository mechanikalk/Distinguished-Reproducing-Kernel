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

/-- A comparison with an arbitrary image in the target core. Test all
    pairings and one step. No choice of target readings or phases. -/
def HCCarry (Q : X → X → Prop) (e o : X)
    {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop)
    {β : Type} (F' : (β → X → Prop) → X → Prop)
    (R' : (β → X) → (β → X) → Prop) (N' : (X × (β → X)) × (X × (β → X)))
    (Z₀ : ((X × (α → X)) × (X × (α → X))) → ((X × (β → X)) × (X × (β → X))) → Prop) : Prop :=
  (∀ U, HCSpan Q e o F R N S U → ∃ U', Z₀ U U') ∧
  ∀ U U', Z₀ U U' →
    HCSpan Q e o F R N S U ∧ HMCore Q e o F' R' N' U' ∧
    (∀ Y Y', Z₀ Y Y' → ∀ x y, HTPair Q e o F U Y x →
      HTPair Q e o F' U' Y' y → SameRow Q x y) ∧
    ∀ V, HOAction Q e o F R U V → ∃ V', HOAction Q e o F' R' U' V' ∧ Z₀ V V'

variable {Z₀ : ((X × (α → X)) × (X × (α → X))) → ((X × (β → X)) × (X × (β → X))) → Prop}

/-- Test the eigenpair on the image alone. The old two-test argument
    extends it to every target observer even when the image is proper. -/
theorem hc_move (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (idx' : IndexSum Q o I' F')
    (carry : HCCarry Q e o F R N S F' R' N' Z₀)
    (ev : HMEigen Q e o F R (HCSpan Q e o F R N S) h U V)
    (first : Z₀ U U') (next : Z₀ V V') (step : HOAction Q e o F' R' U' V') :
    HMEigen Q e o F' R' (HMCore Q e o F' R' N') h U' V' := by
  obtain ⟨_,cu,low,_⟩ := carry.2 _ _ first
  obtain ⟨_,cv,high,_⟩ := carry.2 _ _ next
  have test : HMEigen Q e o F' R' (fun Y' => ∃ Y, Z₀ Y Y') h U' V' := by
    refine ⟨⟨⟨U,first⟩,⟨V,next⟩,step⟩,?_,?_⟩
    · obtain ⟨m,uu,live⟩ := ev.2.1
      obtain ⟨_,pair⟩ := ht_pair_total w idx' (ho_valid cu.1) (ho_valid cu.1)
      exact ⟨_,pair,fun zero => live (am_trans (low _ _ first _ _ uu pair) zero)⟩
    rintro Y' ⟨Y,both⟩ x y uy vy
    have sy := (carry.2 _ _ both).1
    obtain ⟨_,left⟩ := ht_pair_total w idx (ho_valid ev.1.2.2.1) (ho_valid sy.1.1)
    obtain ⟨_,right⟩ := ht_pair_total w idx (ho_valid ev.1.2.2.2.1) (ho_valid sy.1.1)
    exact am_move w (ev.2.2 _ sy _ _ left right) am_refl
      (low _ _ both _ _ left uy) (high _ _ both _ _ right vy)
  have whole := hm_full w idx' test
  exact ⟨⟨cu,cv,step⟩,whole.2.1,fun _ core => whole.2.2 _ core.1⟩

theorem hc_force (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (idx' : IndexSum Q o I' F')
    (carry : HCCarry Q e o F R N S F' R' N' Z₀)
    (sh : S h) :
    ∃ U' V', HMEigen Q e o F' R' (HMCore Q e o F' R' N') h U' V' := by
  obtain ⟨U,V,ev⟩ := one.2.2.2.2.2.2 _ sh
  have small := (hc_eigen w one).mpr ⟨ev,h,sh,am_refl⟩
  obtain ⟨U',first⟩ := carry.1 U small.1.1
  obtain ⟨V',step,next⟩ := (carry.2 _ _ first).2.2.2 V ev.1.2.2
  exact ⟨U',V',hc_move w one.1 idx' carry small first next step⟩

/-- A positive comparison witnesses existence. Necessity makes no
    positivity, linearity, or surjectivity assumption on the comparison. -/
theorem hc_admit (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (idx' : IndexSum Q o I' F') (choose' : HYChoose I' X)
    (seed' : HOSpace Q e o F' R' N')
    (total' : ∀ U', HOSpace Q e o F' R' U' → ∃ V', HOAction Q e o F' R' U' V') :
    (∃ Z₀, HCCarry Q e o F R N S F' R' N' Z₀) ↔
      HCFrame Q e o I' F' R' N' S G := by
  constructor
  · rintro ⟨Z₀,carry⟩
    exact ⟨idx',choose',seed',total',one.2.2.2.2.1,one.2.2.2.2.2.1,
      fun _ => hc_force w one idx' carry⟩
  intro two
  refine ⟨HCLink Q e o F R N F' R' N' S,fun _ => hc_forward w one two,?_⟩
  intro U U' link
  refine ⟨link.1,link.2.1.1,fun _ _ both _ _ => hc_pair w one two link both,?_⟩
  intro V uv
  obtain ⟨_,step⟩ := total' U' link.2.1.1.1
  exact ⟨_,step,hc_next w one two link uv step⟩

#print axioms HCCarry
#print axioms hc_move
#print axioms hc_force
#print axioms hc_admit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
