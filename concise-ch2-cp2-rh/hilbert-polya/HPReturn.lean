import HPCompare
import HPExample
import HPSigned

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop}

/-- Both adjoint laws, the sign lost in the graph comparison, and the
    exact mixed comparison, on the same recovered faces at every unit. -/
theorem hp_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i, Turn Q e o i) ∧
      (∀ i, Turn Q e o i → ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop) (φ ρ ψ σ : α → X) (n : X),
        IndexSum Q o I F ∧ am_mul Q e o i i n ∧ ¬ SameRow Q o n ∧ ¬ SameRow Q i o ∧
        HPMode Q e o K L o I F R φ ρ ∧ HPMode Q e o K L i I F R ψ σ) ∧
      (∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop), IndexSum Q o I F →
        (∀ d, GraphNull Q e o K L d I F R ↔ ∃ φ ρ, HPMode Q e o K L d I F R φ ρ) ∧
        (∀ d z φ ρ i, am_mul Q e o d d z → HPMode Q e o K L d I F R φ ρ → Turn Q e o i →
          ∃ c h g a, am_star Q e o d c ∧ IntrinsicSum Q d c o ∧
            am_mul Q e o i h d ∧ am_mul Q e o i g c ∧
            am_star Q e o h h ∧ am_star Q e o g g ∧ IntrinsicSum Q h g o ∧
            (SameRow Q h g ↔ SameRow Q d o) ∧
            (∀ b, am_mul Q e o i b d → SameRow Q b h) ∧
            am_mul Q e o h h a ∧ IntrinsicSum Q a z o ∧
            HPMode Q e o K L c I F R φ ρ ∧
            (∃ j, I j ∧ ¬ SameRow Q (φ j) o ∧
              ∃ u v, am_mul Q e o h (φ j) u ∧ am_mul Q e o g (φ j) v ∧
                (∀ b, PullsColumn Q e o K L h (φ j) b ↔ SameRow Q b u) ∧
                (∀ b, PullsColumn Q e o K L g (φ j) b ↔ SameRow Q b v) ∧
                (SameRow Q u v ↔ SameRow Q d o)) ∧
            (∀ x y u v t b, am_mul Q e o d x y → am_mul Q e o d u v → IntrinsicSum Q v t o →
              (ap_value Q e o y u b ↔ ap_value Q e o x t b)) ∧
            (∀ x y u v b, am_mul Q e o h x y → am_mul Q e o h u v →
              (ap_value Q e o y u b ↔ ap_value Q e o x v b))) ∧
        (∀ d z t Z φ ρ ψ σ, am_mul Q e o d d z → am_mul Q e o t t Z →
          HPMode Q e o K L d I F R φ ρ → HPMode Q e o K L t I F R ψ σ →
          ∃ A m B, F (fun j => ap_value Q e o (ρ j) (σ j)) A ∧
            F (fun j => ap_value Q e o (φ j) (ψ j)) m ∧
            am_mul Q e o z m B ∧ am_mul Q e o Z m B ∧ IntrinsicSum Q A B o ∧
            (¬ SameRow Q z Z →
              (∀ a, F (fun j => ap_value Q e o (ρ j) (σ j)) a → SameRow Q a o) ∧
              (∀ b, F (fun j => ap_value Q e o (φ j) (ψ j)) b → SameRow Q b o))))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨turn_exists w,fun _ => hp_example w k' l',?_⟩
  intro α I F R idx
  exact ⟨fun _ => hp_mode_iff,fun _ _ _ _ _ dd mode hi => hp_signed w k' l' idx dd mode hi,
    fun _ _ _ _ _ _ _ _ => hp_orthogonal w k' l' idx⟩

/-- Both distinct squares occur together. The mode at the turn itself
    also exhibits two distinct signed readings of one graph witness. -/
theorem hp_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o i c h g n : X) (K L : X → X → X → Prop)
      (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
      (R : (α → X) → (α → X) → Prop) (φ ρ ψ σ : α → X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧
      IndexSum Q o I F ∧ am_mul Q e o i i n ∧ ¬ SameRow Q o n ∧ ¬ SameRow Q i o ∧
      HPMode Q e o K L o I F R φ ρ ∧ HPMode Q e o K L i I F R ψ σ ∧
      am_star Q e o i c ∧ HPMode Q e o K L c I F R ψ σ ∧
      am_mul Q e o i h i ∧ am_mul Q e o i g c ∧ am_star Q e o h h ∧
      am_star Q e o g g ∧ IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      ∃ j, I j ∧ ¬ SameRow Q (ψ j) o ∧ ∃ u v,
        am_mul Q e o h (ψ j) u ∧ am_mul Q e o g (ψ j) v ∧ ¬ SameRow Q u v ∧
        PullsColumn Q e o K L h (ψ j) u ∧ PullsColumn Q e o K L g (ψ j) v ∧
        ¬ ∃ b, PullsColumn Q e o K L h (ψ j) b ∧ PullsColumn Q e o K L g (ψ j) b := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,hi⟩,sample,all⟩,_⟩ := (hp_return (polar_recover sol ee)).2 e ee
  obtain ⟨α,I,F,R,φ,ρ,ψ,σ,n,idx,ii,diff,ni,left,right⟩ := sample i hi
  obtain ⟨c,h,g,_,ic,_,ih,ig,sh,sg,neg,test,_,_,_,again,⟨j,hj,nx,u,v,hu,gv,ch,cg,act⟩,_⟩ :=
    (all α I F R idx).2.1 i n ψ σ i ii right hi
  have live := fun eq : SameRow Q h g =>
    ni (test.mp eq)
  have ne := fun eq : SameRow Q u v => ni (act.mp eq)
  refine ⟨X,Q,e,o,i,c,h,g,n,K,L,α,I,F,R,φ,ρ,ψ,σ,ee,origin,pair,hi,idx,ii,diff,ni,
    left,right,ic,again,ih,ig,sh,sg,neg,live,j,hj,nx,u,v,hu,gv,ne,(ch u).mpr am_refl,(cg v).mpr am_refl,?_⟩
  rintro ⟨b,hb,gb⟩
  exact ne (am_trans (am_rev ((ch b).mp hb)) ((cg b).mp gb))

#print axioms hp_return
#print axioms hp_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
