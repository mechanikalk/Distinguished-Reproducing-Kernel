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

theorem hc_stable (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (span : HCSpan Q e o F R N S U) (uv : HOAction Q e o F R U V) :
    HCSpan Q e o F R N S V := by
  obtain ⟨idx,_,seed,total,_⟩ := one
  refine ⟨hm_stable w idx total seed span.1 uv,?_⟩
  intro Y cy off t vy
  obtain ⟨_,Z,yz,cz⟩ := hm_invariant w idx total seed Y cy
  obtain ⟨_,uz⟩ := ht_pair_total w idx (ho_valid uv.1) (ho_valid cz.1)
  exact am_trans ((hk_symmetry w idx uv).2.2 _ _ yz _ _ vy uz)
    (span.2 Z cz (hz_stable w idx off yz) _ uz)

theorem hc_invariant (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) :
    ∀ U, HCSpan Q e o F R N S U →
      HOSpace Q e o F R U ∧ ∃ V, HOAction Q e o F R U V ∧ HCSpan Q e o F R N S V := by
  intro U span
  obtain ⟨V,uv⟩ := one.2.2.2.1 U span.1.1
  exact ⟨span.1.1,V,uv,hc_stable w one span uv⟩

/-- The one-step action determines each separate reading even when
    the input has a nonzero perpendicular part. -/
theorem hc_step (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (uv : HOAction Q e o F R U V) (first : HCAt Q e o F R N U h x)
    (next : HCAt Q e o F R N V h y) : am_mul Q e o h x y := by
  obtain ⟨idx,_,seed,total,_⟩ := one
  obtain ⟨B,line,agree⟩ := first
  obtain ⟨C,bc⟩ := total B line.1.1
  obtain ⟨_,z,hx,after⟩ := hb_step w idx total seed line bc
  have alt : HCAt Q e o F R N V h z := by
    refine ⟨C,after,?_⟩
    intro Y t test a b cy vy
    obtain ⟨Z,yz⟩ := total Y test.1.1
    obtain ⟨_,_,_,later⟩ := hb_step w idx total seed test yz
    obtain ⟨_,bz⟩ := ht_pair_total w idx (ho_valid bc.1) (ho_valid yz.2.1)
    obtain ⟨_,uz⟩ := ht_pair_total w idx (ho_valid uv.1) (ho_valid yz.2.1)
    exact am_trans ((hk_symmetry w idx bc).2.2 _ _ yz _ _ cy bz)
      (am_trans (agree _ _ later _ _ bz uz)
        (am_rev ((hk_symmetry w idx uv).2.2 _ _ yz _ _ vy uz)))
  exact am_move w hx am_refl am_refl (hc_single w idx (ho_valid uv.2.1) alt next)

theorem hc_decide (w : rw_marked Q e o f M D P) (sum : IndexSum Q o S G) (h : X) :
    (∃ g, S g ∧ SameRow Q g h) ∨ (∀ g, S g → ¬ SameRow Q g h) := by
  refine sum (fun S _ => (∃ g, S g ∧ SameRow Q g h) ∨ (∀ g, S g → ¬ SameRow Q g h))
    (.inr (fun _ bad => bad.elim)) ?_
  intro S G i old _
  rcases old with ⟨g,sg,gh⟩|away
  · exact .inl ⟨g,.inl sg,gh⟩
  rcases hs_row_cases w i h with ih|diff
  · exact .inl ⟨i,.inr rfl,ih⟩
  right
  rintro g (sg|rfl)
  · exact away g sg
  exact diff

/-- Restriction keeps every representative at each listed row and
    acquires no other eigenstate. -/
theorem hc_eigen (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G) :
    HMEigen Q e o F R (HCSpan Q e o F R N S) h U V ↔
      HMEigen Q e o F R (HMCore Q e o F R N) h U V ∧ ∃ g, S g ∧ SameRow Q g h := by
  have idx := one.1
  constructor
  · intro ev
    have old := hm_narrow (hm_invariant w idx one.2.2.2.1 one.2.2.1)
      ev.1.1.1 ev.1.2.1.1 (hm_full w idx ev)
    refine ⟨old,?_⟩
    rcases hc_decide w one.2.2.2.2.1 h with hit|miss
    · exact hit
    have quiet : HZQuiet Q e o F R N S U := by
      intro g sg Y Z other _ uy
      exact ht_orthogonal w idx (hk_full w idx (hm_full w idx old)).1
        (hk_full w idx (hm_full w idx other)).1 (fun hg => miss g sg (am_rev hg)) uy
    obtain ⟨_,uu,live⟩ := ev.2.1
    exact (live (ev.1.1.2 U old.1.1 quiet _ uu)).elim
  rintro ⟨old,g,sg,gh⟩
  have member : HMEigen Q e o F R (HMCore Q e o F R N) g U V :=
    ⟨old.1,old.2.1,fun _ cy _ _ uy vy =>
      am_move w (old.2.2 _ cy _ _ uy vy) (am_rev gh) am_refl am_refl⟩
  have span : HCSpan Q e o F R N S U := by
    refine ⟨old.1.1,?_⟩
    intro Y cy off _ uy
    obtain ⟨_,yu⟩ := ht_pair_total w idx (ho_valid cy.1) (ho_valid old.1.1.1)
    exact (aq_star_zero w (ht_pair_star w idx yu uy)).mpr (off g sg U V member _ yu)
  exact hm_narrow (hc_invariant w one) span (hc_stable w one span old.1.2.2) (hm_full w idx old)

#print axioms hc_stable
#print axioms hc_invariant
#print axioms hc_step
#print axioms hc_decide
#print axioms hc_eigen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
