import HVStep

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

variable {U V H G Y Z J R₀ R₁ : X}
variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

/-- A change of output has two contributions. Keep the columns fixed
    and change the incoming pair, then keep the pair fixed and change
    the columns. All products and additions are recovered readings. -/
def HVMix (Q : X → X → Prop) (e o a b a' b' u v U V x x' : X) : Prop :=
  Combination Q e o a b u v x ∧
    ∃ r s, Combination Q e o a b U V r ∧ Combination Q e o a' b' u v s ∧ IntrinsicSum Q r s x'

theorem hv_add_mix (w : rw_marked Q e o f M D P)
    (one : Combination Q e o a b u v x) (two : Combination Q e o a b h g y)
    (uh : IntrinsicSum Q u h U) (vg : IntrinsicSum Q v g V) (xy : IntrinsicSum Q x y Y) :
    Combination Q e o a b U V Y := by
  obtain ⟨_,_,au,bv,uv⟩ := one
  obtain ⟨_,_,ah,bg,hg⟩ := two
  obtain ⟨r,aU,_⟩ := am_total w (ad_axis w au) U
  obtain ⟨s,bV,_⟩ := am_total w (ad_axis w bv) V
  exact ⟨r,s,aU,bV,raq_medial w uv hg (ag_distrib w uh au ah aU) (ag_distrib w vg bv bg bV) xy⟩

theorem hv_mix_step (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (ra' : Aligned Q e a') (rb' : Aligned Q e b')
    (one : HVStep Q e o z n u h U H x j x' j')
    (two : HVStep Q e o z n v g V G y k y' k'₀)
    (run : HVStep Q e o z n p q r s t c d m)
    (input : HVMix Q e o a b a' b' u v U V p r)
    (bound : HVMix Q e o a b a' b' h g H G q s) :
    HVMix Q e o a b a' b' x y x' y' t d ∧ HVMix Q e o a b a' b' j k j' k'₀ c m := by
  obtain ⟨low,sa,hu,low'⟩ := one
  obtain ⟨high,sb,gv,high'⟩ := two
  obtain ⟨base,sc,sp,step⟩ := run
  obtain ⟨uv,r₁,r₂,x₁,x₂,rr⟩ := input
  obtain ⟨hg,s₁,s₂,h₁,h₂,ss⟩ := bound
  obtain ⟨left,right⟩ := weak_combine w ra rb low high base uv hg
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s₃,add⟩ := plus s₁ p
  have comb := hv_add_mix w h₁ uv hu gv add
  have join := an_swap w (az_rotate w (an_swap w ss) add sp)
  obtain ⟨d₁,cd₁⟩ := combine_total w ra rb x' y'
  obtain ⟨m₁,cm₁⟩ := combine_total w ra rb j' k'₀
  obtain ⟨d₂,cd₂⟩ := combine_total w ra' rb' x y
  obtain ⟨m₂,cm₂⟩ := combine_total w ra' rb' j k
  have first := combine_step w low' high' x₁ comb cd₁ cm₁
  have second := combine_step w low high x₂ h₂ cd₂ cm₂
  have add' : ∀ {x y t}, IntrinsicSum Q x y t → Combination Q e o e e x y t :=
    fun {_ _ _} eq => ⟨_,_,am_one_left,am_one_left,eq⟩
  obtain ⟨⟨_,_,e₁,e₂,dd⟩,⟨_,_,e₃,e₄,mm⟩⟩ :=
    weak_combine w am_unit am_unit first second step (add' rr) (add' join)
  exact ⟨⟨left,d₁,d₂,cd₁,cd₂,(ag_rows w (am_congr w e₁ am_one_left am_refl am_refl)
    (am_congr w e₂ am_one_left am_refl am_refl) am_refl).mp dd⟩,
    right,m₁,m₂,cm₁,cm₂,(ag_rows w (am_congr w e₃ am_one_left am_refl am_refl)
      (am_congr w e₄ am_one_left am_refl am_refl) am_refl).mp mm⟩

#print axioms HVMix
#print axioms hv_add_mix
#print axioms hv_mix_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
