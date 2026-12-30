import HCExample
import HCSelect
import HCCarry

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
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {a₁ b₁ a₂ b₂ : X}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

/-- The unchanged input supplies two measured faces. At every nonzero
    prime power, the old walk tests membership on any recovered order.
    Compare the resulting columns line by line and measure what is lost. -/
theorem hc_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧
      ∀ i, Turn Q e o i →
        (∀ m C, HVSequence Q e o i m C →
          ((m = e ∧ C = HVId e o) ∨
            ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
              (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
              (A B : X → X → (α → X) → (α → X) → Prop),
              HVCopy Q e o K L i m C W I F ι A B ∧ HYChoose I X) ∧
          ∀ (W : X → X → X → (X → X → X → Prop) → Prop)
            (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
            (A B : X → X → (α → X) → (α → X) → Prop),
            HVCopy Q e o K L i m C W I F ι A B → HYChoose I X →
            (∃ J H N, HQTwin Q e o I F ι A J H N) ∧
            HVLaw Q e o K L i m C W I F ι A ∧
            ∀ J H N, HQTwin Q e o I F ι A J H N →
            HMLaw Q e o J H (HKJoin ι ι A A o o) N ∧
            ∀ p n a x, PrimeEquation Q e o i p → NormAt Q e o p n →
              rpow_at Q e o p a x → Associate Q e o i x m → ¬ SameRow Q a o →
              (∀ h d z, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z →
                (ProbeTrace Q e o K L i d x o ↔
                  ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
                    (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V) ∧
                (ProbeTrace Q e o K L i d p o →
                  ((∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
                    (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V) ↔
                    ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a))) ∧
              ∀ S G, IndexSum Q o S G → (∀ g h, S g → S h → SameRow Q g h → g = h) →
                (HCFrame Q e o J H (HKJoin ι ι A A o o) N S G ↔
                  ∀ h, S h → Aligned Q e h ∧ ∃ d, am_mul Q e o i h d ∧ ProbeTrace Q e o K L i d x o) ∧
                ∀ b, IntrinsicSum Q a a b → HCFrame Q e o J H (HKJoin ι ι A A o o) N S G →
                  ∃ k, HYList Q e o S G k ∧ (∀ l, HYList Q e o S G l → SameRow Q l k) ∧
                    HZMass Q e o J H (HKJoin ι ι A A o o) N S G k b ∧
                    (HYSpans Q e o H (HKJoin ι ι A A o o) N S ↔ SameRow Q k b)) ∧
        (∀ S G (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))),
          HCFrame Q e o I F R N S G →
          HCFamily Q e o I F R N S G ∧
          ∀ (β : Type) (I' : β → Prop) (F' : (β → X → Prop) → X → Prop)
            (R' : (β → X) → (β → X) → Prop) (N' : (X × (β → X)) × (X × (β → X))),
            (∀ Z₀, HCCarry Q e o F R N S F' R' N' Z₀ → IndexSum Q o I' F' →
              ∀ h U V U' V', HMEigen Q e o F R (HCSpan Q e o F R N S) h U V →
                Z₀ U U' → Z₀ V V' → HOAction Q e o F' R' U' V' →
                HMEigen Q e o F' R' (HMCore Q e o F' R' N') h U' V') ∧
            (IndexSum Q o I' F' → HYChoose I' X → HOSpace Q e o F' R' N' →
              (∀ U', HOSpace Q e o F' R' U' → ∃ V', HOAction Q e o F' R' U' V') →
              ((∃ Z₀, HCCarry Q e o F R N S F' R' N' Z₀) ↔ HCFrame Q e o I' F' R' N' S G)) ∧
            (HCFrame Q e o I' F' R' N' S G →
            HCBridge Q e o I F R N I' F' R' N' S ∧
            (∀ U, HMCore Q e o F R N U →
              ∃ U', HCSpan Q e o F' R' N' S U' ∧ HCTrial Q e o F R N F' R' N' S U U') ∧
            (∀ U U' x y, HMCore Q e o F R N U → HCSpan Q e o F' R' N' S U' →
              HCTrial Q e o F R N F' R' N' S U U' →
              HTPair Q e o F U U x → HTPair Q e o F' U' U' y →
              (SameRow Q x y ↔ HCSpan Q e o F R N S U) ∧
              ∃ T t, HZCut Q e o F R N S U T ∧ HTPair Q e o F T T t ∧
                IntrinsicSum Q y t x ∧ ro_real_square Q e o t) ∧
            (∀ k b, HZMass Q e o I F R N S G k b → (HYSpans Q e o F R N S ↔ SameRow Q k b) →
              (HCSpan Q e o F R N S N ↔ SameRow Q k b) ∧
              (HCWhole Q e o F R N S ↔ SameRow Q k b) ∧
              (HCFull Q e o F R N F' R' N' S ↔ SameRow Q k b)) ∧
            ∀ (γ : Type) (I'' : γ → Prop) (F'' : (γ → X → Prop) → X → Prop)
              (R'' : (γ → X) → (γ → X) → Prop) (N'' : (X × (γ → X)) × (X × (γ → X))),
              HCFrame Q e o I'' F'' R'' N'' S G →
              ∀ U U' U'', HCLink Q e o F R N F' R' N' S U U' →
                HCLink Q e o F' R' N' F'' R'' N'' S U' U'' → HCLink Q e o F R N F'' R'' N'' S U U'')) ∧
        HCExample Q e o K L i
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨turn_exists w,?_⟩
  intro i hi
  refine ⟨?_,?_,hc_example w k' l' hi⟩
  · intro m C seq
    refine ⟨hy_copy w hi k' l' seq,?_⟩
    intro W α I F ι A B copy choose
    refine ⟨hq_twin w copy.1,hv_law w hi k' l' seq copy,?_⟩
    intro J H N twin
    refine ⟨hm_law w twin.1 (hz_ready w copy twin) twin.2.2.2.1,?_⟩
    intro p n a x hp pn pow xm na
    constructor
    · intro h d z rh ih dd
      exact ⟨hc_trace w k' l' hi hp pn pow xm seq copy twin na rh ih dd,
        hc_odd w k' l' hi hp pn pow xm seq copy twin na rh ih dd⟩
    intro S G sum sep
    refine ⟨hc_select w k' l' hi hp pn pow xm seq copy twin na choose sum sep,?_⟩
    intro b ab frame
    exact hc_power w k' l' hi hp pn pow xm seq copy twin choose na ab sum sep frame.2.2.2.2.2.2
  intro S G α I F R N one
  refine ⟨hc_family w one,?_⟩
  intro β I' F' R' N'
  refine ⟨fun _ carry idx' _ _ _ _ _ => hc_move w one.1 idx' carry,hc_admit w one,?_⟩
  intro two
  refine ⟨hc_bridge w one two,fun _ => hc_try w one two,
    fun _ _ _ _ => hc_norm w one two,?_,?_⟩
  · intro k b mass spans
    have whole := hc_whole w one mass spans
    exact ⟨whole.1,whole.2,hc_full w one two mass spans⟩
  intro γ I'' F'' R'' N'' three U U' U''
  exact hc_path w one two three

theorem hc_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HCExample Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (hc_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2⟩

#print axioms hc_return
#print axioms hc_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
