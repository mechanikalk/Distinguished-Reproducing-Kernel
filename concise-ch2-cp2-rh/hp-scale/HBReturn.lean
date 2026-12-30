import HBExample
import HBPhase
import HBAction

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

/-- Test the actual action before comparing tables. The arbitrary
    relation is quantified separately from the oriented construction. -/
theorem hb_return (given : (∃ x y, Q x y) ∧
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
        (∀ p n h d z, PrimeEquation Q e o i p → NormAt Q e o p n →
          am_mul Q e o i h d → Aligned Q e h → am_mul Q e o d d z →
          ProbeTrace Q e o K L i d p o → ∀ k, rc_count Q e o k →
          ∃ b a x r D₀ T₁, IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a ∧
            rpow_at Q e o p a x ∧ ProbeTrace Q e o K L i d x o ∧ HASite Q e o K L i p a x h r D₀ ∧
            HBView Q e o h r T₁) ∧
        (∀ h r T₁, HBView Q e o h r T₁ →
          (∀ x y, Aligned Q e x → Aligned Q e y → ∃ m, T₁ x y m) ∧
          (∀ x y m z, T₁ x y m → am_star Q e o y z →
            Aligned Q e m ∧ ∃ t, am_mul Q e o x z t ∧ am_mul Q e o r m t) ∧
          ∀ s T₂, HBView Q e o h s T₂ →
            (∀ J₀, HBFit Q e T₁ T₂ J₀ →
              (∀ c, Aligned Q e c → J₀ e c →
                (∃ k, NormAt Q e o c k ∧ am_mul Q e o k r s) ∧
                ∀ x u, Aligned Q e x → Aligned Q e u → J₀ x u → am_mul Q e o c x u) ∧
              (∀ u, Aligned Q e u →
                ∃ x v, Aligned Q e x ∧ Aligned Q e v ∧ J₀ x v ∧ SameRow Q v u) ∧
              ∀ x y u v, Aligned Q e x → Aligned Q e u → Aligned Q e v →
                J₀ x u → J₀ y v → am_mul Q e o h x y → am_mul Q e o h u v) ∧
            (∀ c, Aligned Q e c → (HBFit Q e T₁ T₂ (am_mul Q e o c) ↔
              ∃ k, NormAt Q e o c k ∧ am_mul Q e o k r s)) ∧
            (∃ c, HBPositive Q e o T₁ T₂ c) ∧
            (∀ c, HBPositive Q e o T₁ T₂ c →
              (∀ d, HBPositive Q e o T₁ T₂ d → SameRow Q c d) ∧
              (∀ d, HBPositive Q e o T₂ T₁ d → am_mul Q e o c d e ∧
                ∃ j x y, am_star Q e o i j ∧ am_mul Q e o i c x ∧ am_mul Q e o j d y ∧
                  ¬ SameRow Q x c ∧ HBFit Q e T₁ T₂ (am_mul Q e o x) ∧
                  HBFit Q e T₂ T₁ (am_mul Q e o y) ∧ am_mul Q e o x y e) ∧
              ∀ t T₃, HBView Q e o h t T₃ → ∀ d g, HBPositive Q e o T₂ T₃ d →
                HBPositive Q e o T₁ T₃ g → am_mul Q e o c d g) ∧
            ∀ p a u q b v D₀ E₀, HASite Q e o K L i p a u h r D₀ →
              HASite Q e o K L i q b v h s E₀ →
              (∀ c, Aligned Q e c → (HBFit Q e T₁ T₂ (am_mul Q e o c) ↔
                ∃ k, NormAt Q e o c k ∧ am_mul Q e o k b a)) ∧
              ∀ c d x y, HBFit Q e T₁ T₂ (am_mul Q e o c) →
                am_mul Q e o c r x → am_mul Q e o d s y →
                (HACommon Q e o D₀ E₀ x y ↔ am_mul Q e o c d e)) ∧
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
            ∀ J H N, HQTwin Q e o I F ι A J H N →
            ∀ h U V, HMEigen Q e o H (HKJoin ι ι A A o o)
              (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V →
            HBAction Q e o J H (HKJoin ι ι A A o o) N h ∧
            ∀ Y r, HWPart Q e o H N U Y → HTPair Q e o H Y N r →
              HBView Q e o h r (HBGram Q e o H (HKJoin ι ι A A o o) N h)) ∧
        HBExample Q e o K L i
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
  refine ⟨?_,?_,?_,hb_example w k' l' hi⟩
  · intro p n h d z hp pn ih rh dd lead k ck
    obtain ⟨b,a,x,r,D₀,kk,be,pow,trace,site⟩ := ha_odd w k' l' hi hp pn ih rh dd lead ck
    obtain ⟨T₁,one⟩ := hb_view site
    exact ⟨b,a,x,r,D₀,T₁,kk,be,pow,trace,site,one⟩
  · intro h r T₁ one
    refine ⟨fun _ _ => hb_total w one,fun _ _ _ _ => hb_value w one,?_⟩
    intro s T₂ two
    refine ⟨?_,fun _ => hb_exact w one two,hb_root w one two,?_,?_⟩
    · intro J₀ fit
      exact ⟨fun _ => hb_force w one two fit,fun _ => hb_onto w one two fit,
        fun _ _ _ _ => hb_shift w one two fit⟩
    · intro c first
      exact ⟨fun _ => hb_single w one two first,fun _ back =>
        ⟨hb_inverse w one two first back,hb_rotate w hi one two first back⟩,
        fun _ _ three _ _ => hb_path w one two three first⟩
    intro p a u q b v D₀ E₀ left right
    exact ⟨fun _ => hb_count w k' l' hi left right one two,
      fun _ _ _ _ => hb_reverse w left right one two⟩
  intro m C seq
  refine ⟨hy_copy w hi k' l' seq,?_⟩
  intro W α I F ι A B copy choose
  refine ⟨hq_twin w copy.1,?_⟩
  intro J H N twin h U V ev
  exact ⟨hb_action w twin.1 (hz_ready w copy twin) twin.2.2.2.1 ev,
    fun Y _ part yn => ⟨_,J,H,_,N,U,V,Y,twin.1,twin.2.2.2.1,ev,part,yn,rfl⟩⟩

theorem hb_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HBExample Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (hb_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2.2⟩

#print axioms hb_return
#print axioms hb_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
