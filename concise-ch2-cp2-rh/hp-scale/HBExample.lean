import HBMixed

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

/-- The same signed observation at the first, third and seventh powers.
    Compare the direct and two-step transfers. Keep the failed unit trial
    alongside the passing rescaled mixed comparison. -/
def HBExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q h d z b a x u j r t s D₀ F₀ E₀ T₁ T₂ T₃ c g l m k y v,
    IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧
    IntrinsicSum Q e n q ∧ am_mul Q e o h h q ∧ am_mul Q e o i h d ∧
    am_mul Q e o d d z ∧ IntrinsicSum Q q q b ∧ IntrinsicSum Q b e a ∧ ¬ SameRow Q a e ∧
    SameRow Q j q ∧
    HASite Q e o K L i p e p h r D₀ ∧ HASite Q e o K L i p j u h t F₀ ∧
    HASite Q e o K L i p a x h s E₀ ∧
    HBView Q e o h r T₁ ∧ HBView Q e o h t T₂ ∧ HBView Q e o h s T₃ ∧
    HBPositive Q e o T₁ T₂ c ∧ HBPositive Q e o T₂ T₃ g ∧
    HBPositive Q e o T₁ T₃ l ∧ HBPositive Q e o T₃ T₁ m ∧
    am_mul Q e o c g l ∧ am_mul Q e o l m e ∧
    NormAt Q e o l k ∧ am_mul Q e o k a e ∧
    ¬ HBFit Q e T₁ T₃ (am_mul Q e o e) ∧ ¬ HACommon Q e o D₀ E₀ r s ∧
    am_mul Q e o l r y ∧ am_mul Q e o m s v ∧ HACommon Q e o D₀ E₀ y v

theorem hb_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : HBExample Q e o K L i := by
  obtain ⟨p,n,q,h,d,z,b,a,x,r,s,D₀,E₀,ei,ee,hp,pn,en,hh,ih,dd,_,lead,qq,be,diff,_,_,
    first,last,_,_,_,_,fail,_⟩ := ha_example w k' l' hi
  obtain ⟨n',j,u,t,F₀,nn,nj,_,_,mid⟩ :=
    ha_odd w k' l' hi hp pn ih (ad_axis w hh) dd lead (count_one w)
  have jq := (an_group w).single
    ((ag_rows w ((an_group w).single nn ee) am_refl am_refl).mp nj) (an_swap w en)
  obtain ⟨T₁,one⟩ := hb_view first
  obtain ⟨T₂,two⟩ := hb_view mid
  obtain ⟨T₃,three⟩ := hb_view last
  obtain ⟨c,cm⟩ := hb_root w one two
  obtain ⟨g,gm⟩ := hb_root w two three
  obtain ⟨l,lm⟩ := hb_root w one three
  obtain ⟨m,mm⟩ := hb_root w three one
  have back := hb_inverse w one three lm mm
  have rl := am_star_axis w (ro_self w lm.1.1)
  obtain ⟨k,lk,ka⟩ := (hb_count w k' l' hi first last one three rl).mp lm.2
  obtain ⟨y,ly,_⟩ := am_total w rl r
  obtain ⟨v,mv,_⟩ := am_total w (am_star_axis w (ro_self w mm.1.1)) s
  refine ⟨p,n,q,h,d,z,b,a,x,u,j,r,t,s,D₀,F₀,E₀,T₁,T₂,T₃,c,g,l,m,k,y,v,
    ei,ee,hp,en,hh,ih,dd,qq,be,diff,jq,first,mid,last,one,two,three,cm,gm,lm,mm,
    hb_path w one two three cm gm lm,back,lk,ka,?_,fail,ly,mv,
    (hb_reverse w first last one three lm.2 ly mv).mpr back⟩
  intro unit
  obtain ⟨_,mag,ua⟩ := (hb_count w k' l' hi first last one three am_unit).mp unit
  have same := norm_unique w mag (show NormAt Q e o e e from ⟨e,am_star_one,am_one_left⟩)
  exact diff (am_congr w am_one_left ua (am_rev same) am_refl)

#print axioms HBExample
#print axioms hb_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
