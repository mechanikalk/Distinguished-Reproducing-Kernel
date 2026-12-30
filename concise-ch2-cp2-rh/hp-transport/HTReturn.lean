import HTDomain
import HTSigns
import HTBalance
import HTEdge

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- A common paired relation for every fixed family of comparisons.
    The adjoint test, possible outputs and all signed readings use
    the same graph. A live zero mode survives the passage both ways. -/
theorem ht_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧
      (∀ p, Aligned Q e p → ∃ (α : Type) (j k : α) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop),
          IndexSum Q o I F ∧ ¬ j = k ∧ (∀ t, I t ↔ t = j ∨ t = k) ∧
          (∀ φ ρ, R φ ρ ↔ HTEdge Q e o K L p j k φ ρ) ∧
          (∀ x, ∃ φ ρ, R φ ρ ∧ φ k = x) ∧
          ¬ GraphNull Q e o K L o I F R ∧
          ∃ U V W a b,
            HTEigen Q e o F R o U V ∧ HTAction Q e o F R U W ∧
            HTPair Q e o F W W a ∧ ¬ SameRow Q a o ∧ HTPair Q e o F V W b ∧ SameRow Q b o) ∧
      (∀ i, Turn Q e o i → ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop) (φ ρ ψ σ : α → X) (n h g j k l m : X),
        IndexSum Q o I F ∧ am_mul Q e o i i n ∧ ¬ SameRow Q o n ∧ ¬ SameRow Q i o ∧
        HPMode Q e o K L o I F R φ ρ ∧ HPMode Q e o K L i I F R ψ σ ∧
        am_mul Q e o i h i ∧ IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
        HTEigen Q e o F R o ((e,φ),(j,ρ)) ((o,φ),(e,ρ)) ∧
        HTEigen Q e o F R h ((e,ψ),(k,σ)) ((h,ψ),(e,σ)) ∧
        HTEigen Q e o F R g ((e,ψ),(l,σ)) ((g,ψ),(e,σ)) ∧
        HTPair Q e o F ((e,ψ),(k,σ)) ((e,ψ),(l,σ)) m ∧ SameRow Q m o) ∧
      (∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop), IndexSum Q o I F →
        (∀ p q, Aligned Q e p → Aligned Q e q →
          (HTBalance Q e o F R p q ↔ SameRow Q p q ∨
            ∀ A E B C x, HTForth Q e o F R A E → HTBack Q e o F R B C →
              HTRead Q e o F C A x → SameRow Q x o)) ∧
        (∀ d z φ ρ p q, am_mul Q e o d d z → HPMode Q e o K L d I F R φ ρ →
          ¬ SameRow Q d o → Aligned Q e p → Aligned Q e q →
          (HTBalance Q e o F R p q ↔ SameRow Q p q)) ∧
        (∀ U V, HTAction Q e o F R U V ↔ HTTest Q e o F R U V) ∧
        (∀ U V Z, HTAction Q e o F R U V → HTValid Q e Z →
          (HTAction Q e o F R U Z ↔
            ∀ W Y, HTAction Q e o F R W Y → ∀ a b,
              HTPair Q e o F V W a → HTPair Q e o F Z W b → SameRow Q a b)) ∧
        (∀ h U V, HTEigen Q e o F R h U V → am_star Q e o h h) ∧
        (∀ h g U V W Y m, HTEigen Q e o F R h U V → HTEigen Q e o F R g W Y →
          ¬ SameRow Q h g → HTPair Q e o F U W m → SameRow Q m o) ∧
        (∀ d z h a φ ρ, am_mul Q e o d d z → am_mul Q e o h h a → IntrinsicSum Q a z o →
          R φ ρ → (∃ j, I j ∧ ¬ SameRow Q (φ j) o) →
          (HPMode Q e o K L d I F R φ ρ ↔
            ∃ B, HTEigen Q e o F R h ((e,φ),B) ((h,φ),(e,ρ)))) ∧
        (∀ d z φ ρ i, am_mul Q e o d d z → HPMode Q e o K L d I F R φ ρ →
          Turn Q e o i → ∃ h g k l, am_mul Q e o i h d ∧ am_star Q e o h h ∧ am_star Q e o g g ∧
            IntrinsicSum Q h g o ∧ (SameRow Q h g ↔ SameRow Q d o) ∧
            HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) ∧
            HTEigen Q e o F R g ((e,φ),(l,ρ)) ((g,φ),(e,ρ)) ∧
            (¬ SameRow Q d o → ∃ m, HTPair Q e o F ((e,φ),(k,ρ)) ((e,φ),(l,ρ)) m ∧
              SameRow Q m o)))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨turn_exists w,fun _ => ht_edge w k' l',fun _ => ht_example w k' l',?_⟩
  intro α I F R idx
  refine ⟨fun _ _ => ht_balance w idx,fun _ _ _ _ _ _ => ht_forced w k' l' idx,
    fun _ _ => ht_self w idx,fun _ _ _ => ht_domain w idx,fun _ _ _ => ht_real w idx,
    fun _ _ _ _ _ _ _ => ht_orthogonal w idx,?_,fun _ _ _ _ _ => ht_signs w k' l' idx⟩
  intro d z h a φ ρ dd hh az mem live
  constructor
  · intro mode
    obtain ⟨k,ev⟩ := ht_lift w k' l' idx dd hh az mode
    exact ⟨(k,ρ),ev⟩
  rintro ⟨B,ev⟩
  exact ht_recover w k' l' idx dd hh az mem live ev

/-- One common action giving a live zero state and two orthogonal
    opposite states for a single original observation. -/
theorem ht_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop)
      (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
      (R : (α → X) → (α → X) → Prop) (φ ρ ψ σ : α → X) (n h g j k l m : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧
      (∀ p, Aligned Q e p → ∃ (α : Type) (j k : α) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop),
          IndexSum Q o I F ∧ ¬ j = k ∧ (∀ t, I t ↔ t = j ∨ t = k) ∧
          (∀ φ ρ, R φ ρ ↔ HTEdge Q e o K L p j k φ ρ) ∧
          (∀ x, ∃ φ ρ, R φ ρ ∧ φ k = x) ∧
          ¬ GraphNull Q e o K L o I F R ∧
          ∃ U V W a b,
            HTEigen Q e o F R o U V ∧ HTAction Q e o F R U W ∧
            HTPair Q e o F W W a ∧ ¬ SameRow Q a o ∧ HTPair Q e o F V W b ∧ SameRow Q b o) ∧
      IndexSum Q o I F ∧ am_mul Q e o i i n ∧ ¬ SameRow Q o n ∧ ¬ SameRow Q i o ∧
      HPMode Q e o K L o I F R φ ρ ∧ HPMode Q e o K L i I F R ψ σ ∧
      am_mul Q e o i h i ∧ IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      HTEigen Q e o F R o ((e,φ),(j,ρ)) ((o,φ),(e,ρ)) ∧
      HTEigen Q e o F R h ((e,ψ),(k,σ)) ((h,ψ),(e,σ)) ∧
      HTEigen Q e o F R g ((e,ψ),(l,σ)) ((g,ψ),(e,σ)) ∧
      HTPair Q e o F ((e,ψ),(k,σ)) ((e,ψ),(l,σ)) m ∧ SameRow Q m o := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,edge,sample,_⟩,_⟩ := (ht_return (polar_recover sol ee)).2 e ee
  obtain ⟨α,I,F,R,φ,ρ,ψ,σ,n,h,g,j,k,l,m,checks⟩ := sample i hi
  exact ⟨X,Q,e,o,i,K,L,α,I,F,R,φ,ρ,ψ,σ,n,h,g,j,k,l,m,ee,origin,pair,hi,edge,checks⟩

#print axioms ht_return
#print axioms ht_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
