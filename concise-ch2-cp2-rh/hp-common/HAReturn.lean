import HAExample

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

/-- Construct each nonempty order and support for forming sums before
    any shift, sign or finite family is specified. Test any such copy. -/
theorem ha_return (given : (∃ x y, Q x y) ∧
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
          ∃ b a x r D₀, IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a ∧
            rpow_at Q e o p a x ∧ ProbeTrace Q e o K L i d x o ∧ HASite Q e o K L i p a x h r D₀) ∧
        (∀ p a u q b v h r s D₀ E₀, HASite Q e o K L i p a u h r D₀ →
          HASite Q e o K L i q b v h s E₀ →
          (HACommon Q e o D₀ E₀ r s ↔ SameRow Q a b) ∧
          (∀ x y z, am_star Q e o x z → Aligned Q e y →
            (HACommon Q e o D₀ E₀ y x ↔ SameRow Q z y))) ∧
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
            (∀ S G, IndexSum Q o S G →
              (∀ g j, S g → S j → SameRow Q g j → g = j) →
              (∀ j, S j → ∃ B₁ B₂, HMEigen Q e o H (HKJoin ι ι A A o o)
                (HMCore Q e o H (HKJoin ι ι A A o o) N) j B₁ B₂) →
              S h → HZProject Q e o J H (HKJoin ι ι A A o o) N S ∧
              ∀ T, HZCut Q e o H (HKJoin ι ι A A o o) N S N T →
              ∀ B₃, HASignal Q e o H (HKJoin ι ι A A o o) N h B₃ →
              ∀ Y, HMCore Q e o H (HKJoin ι ι A A o o) T Y →
              ∀ t, HTPair Q e o H B₃ Y t → SameRow Q t o) ∧
            (∀ P₀, HWPart Q e o H N U P₀ → ∀ x y,
              HARead Q e o H (HKJoin ι ι A A o o) N h P₀ x y ↔ Aligned Q e x ∧ SameRow Q x y) ∧
            ∀ p n, PrimeEquation Q e o i p → NormAt Q e o p n →
            ∀ a x, rpow_at Q e o p a x → Associate Q e o i x m → ¬ SameRow Q a o →
            ∃ Y r, HWPart Q e o H N U Y ∧ HTPair Q e o H Y N r ∧
              HASite Q e o K L i p a x h r (HARead Q e o H (HKJoin ι ι A A o o) N h Y)) ∧
        HAExample Q e o K L i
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
  refine ⟨fun _ _ _ _ _ hp pn ih rh dd lead _ ck => ha_odd w k' l' hi hp pn ih rh dd lead ck,
    fun _ _ _ _ _ _ _ _ _ _ _ one two =>
      ⟨ha_common w k' l' hi one two,fun _ _ _ => ha_reverse w one two⟩,
    ?_,ha_example w k' l' hi⟩
  intro m C seq
  refine ⟨hy_copy w hi k' l' seq,?_⟩
  intro W α I F ι A B copy choose
  refine ⟨hq_twin w copy.1,?_⟩
  intro J H N twin h U V ev
  have seed := twin.2.2.2.1
  refine ⟨?_,fun _ part _ _ => ha_read w twin.1 seed ev part,
    fun _ _ hp pn _ _ pow xm na => ha_site w hp pn pow xm na seq copy twin ev⟩
  intro S G sum sep present sh
  have proj := hz_project w twin.1 (hy_choose_join twin.2.1 choose choose)
    (hz_ready w copy twin) seed sum sep present
  exact ⟨proj,fun _ cut _ read _ core _ by' =>
    ha_silent w twin.1 seed ev read proj sh cut core by'⟩

theorem ha_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ HAExample Q e o K L i := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,law⟩,_⟩ := (ha_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,i,ee,origin,pair,hi,(law i hi).2.2.2⟩

#print axioms ha_return
#print axioms ha_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
