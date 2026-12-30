import HTRecover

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

/-- Both signs on one action for the same unaltered graph member.
    The opposite states pair to zero at every live displacement. -/
theorem ht_signs (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F)
    (dd : am_mul Q e o d d z) (mode : HPMode Q e o K L d I F R φ ρ) (hi : Turn Q e o i) :
    ∃ h g k l, am_mul Q e o i h d ∧ am_star Q e o h h ∧ am_star Q e o g g ∧
      IntrinsicSum Q h g o ∧ (SameRow Q h g ↔ SameRow Q d o) ∧
      HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) ∧
      HTEigen Q e o F R g ((e,φ),(l,ρ)) ((g,φ),(e,ρ)) ∧
      (¬ SameRow Q d o → ∃ m, HTPair Q e o F ((e,φ),(k,ρ)) ((e,φ),(l,ρ)) m ∧
        SameRow Q m o) := by
  obtain ⟨c,h,g,a,_,_,ih,_,sh,sg,neg,test,_,hh,az,_⟩ := hp_adjoint w k' l' idx dd mode hi
  obtain ⟨u,hg,_⟩ := am_total w (am_star_axis w sh) g
  obtain ⟨v,gg,_⟩ := am_total w (am_star_axis w sg) g
  have p := ag_distrib w neg hh hg (am_zero_right w (am_star_axis w sh))
  have q := ad_right w (an_group w) neg hg gg am_zero_left
  have gg' := am_move w gg am_refl am_refl (an_unique w q (an_swap w p))
  obtain ⟨k,left⟩ := ht_lift w k' l' idx dd hh az mode
  obtain ⟨l,right⟩ := ht_lift w k' l' idx dd gg' az mode
  refine ⟨h,g,k,l,ih,sh,sg,neg,test,left,right,?_⟩
  intro live
  obtain ⟨m,pair⟩ := ht_pair_total w idx (ht_symmetric w idx left.1).1 (ht_symmetric w idx right.1).1
  exact ⟨m,pair,ht_orthogonal w idx left right (fun eq => live (test.mp eq)) pair⟩

/-- A single relation carries a live zero state and both nonzero signs. -/
theorem ht_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
      (R : (α → X) → (α → X) → Prop) (φ ρ ψ σ : α → X) (n h g j k l m : X),
      IndexSum Q o I F ∧ am_mul Q e o i i n ∧ ¬ SameRow Q o n ∧ ¬ SameRow Q i o ∧
      HPMode Q e o K L o I F R φ ρ ∧ HPMode Q e o K L i I F R ψ σ ∧
      am_mul Q e o i h i ∧ IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      HTEigen Q e o F R o ((e,φ),(j,ρ)) ((o,φ),(e,ρ)) ∧
      HTEigen Q e o F R h ((e,ψ),(k,σ)) ((h,ψ),(e,σ)) ∧
      HTEigen Q e o F R g ((e,ψ),(l,σ)) ((g,ψ),(e,σ)) ∧
      HTPair Q e o F ((e,ψ),(k,σ)) ((e,ψ),(l,σ)) m ∧ SameRow Q m o := by
  obtain ⟨α,I,F,R,φ,ρ,ψ,σ,n,idx,ii,diff,ni,zero,turn⟩ := hp_example w k' l' hi
  obtain ⟨j,first⟩ := ht_lift (h:=o) w k' l' idx am_zero_left am_zero_left
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 zero
  obtain ⟨h,g,k,l,ih,_,_,neg,test,left,right,orth⟩ := ht_signs w k' l' idx ii turn hi
  obtain ⟨m,pair,blank⟩ := orth ni
  exact ⟨α,I,F,R,φ,ρ,ψ,σ,n,h,g,j,k,l,m,idx,ii,diff,ni,zero,turn,ih,neg,
    fun eq => ni (test.mp eq),first,left,right,pair,blank⟩

#print axioms ht_signs
#print axioms ht_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
