import HKReady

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

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {S₀ : ((X → X → X) × α × β) → Prop}
variable {H : (((X → X → X) × α × β) → X → Prop) → X → Prop}
variable {Φ Ρ : ((X → X → X) × α × β) → X}

theorem hk_aligned (w : rw_marked Q e o f M D P)
    (ax : Aligned Q e x) (xy : SameRow Q x y) : Aligned Q e y :=
  ad_axis w (am_move w (am_one_right w ax) xy am_refl am_refl)

/-- The first input of the new edge is exactly the internal value
    used to append the old form. The new endpoint remains free. -/
theorem hk_append (w : rw_marked Q e o f M D P)
    (cover : HKCover I J ι κ S₀) (split : HKSplit Q ι κ F G H)
    (hj : J κ) (head : HKHead Q κ B)
    (left : HKFit Q e o K L d I F A T)
    (right : HKFit Q e o K L d J G B (fun x y C => C = WeakEdge Q e o K L d p x y)) :
    HKFit Q e o K L d S₀ H (HKJoin ι κ A B) (AppendEdge Q e o K L d p T) := by
  constructor
  · rintro x y Φ Ρ ⟨μ,a,b⟩ axis
    obtain ⟨low,high⟩ := (hk_axis cover).mp axis
    have rμ := hk_aligned w (high _ hj) (head _ _ _ _ b).1
    obtain ⟨C,first,c⟩ := left.1 _ _ _ _ a low
    obtain ⟨_,rfl,f⟩ := right.1 _ _ _ _ b high
    exact ⟨_,⟨μ,C,rμ,first,rfl⟩,hk_glue (Φ:=Φ) (Ρ:=Ρ) split c f⟩
  rintro x y _ ax ⟨μ,C,rμ,first,rfl⟩
  obtain ⟨φ,ρ,a,low,c⟩ := left.2 _ _ _ ax first
  obtain ⟨ψ,σ,b,high,f⟩ := right.2 μ y _ rμ rfl
  exact ⟨HKPut φ ψ,HKPut ρ σ,⟨μ,a,b⟩,(hk_axis cover).mpr ⟨low,high⟩,
    hk_glue (Φ:=HKPut φ ψ) (Ρ:=HKPut ρ σ) split c f⟩

/-- One graph, one sum and one initial position work for every
    displacement. The same assembly also works for all boundary data. -/
def HKSegment (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop) : Prop :=
  ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop),
    HKReady Q e o I F ι A ∧
      ∀ d z, am_mul Q e o d d z → HKFit Q e o K L d I F A (W d)

theorem hk_segment (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (word : HKWord Q e o K L i q W) : HKSegment Q e o K L W := by
  refine word (fun _ T => HKSegment Q e o K L T) ?_ ?_
  · intro p b _ pe
    exact ⟨X,_,_,e,HKCell Q e o p,hk_ready_cell w (ad_axis w pe),
      fun _ _ dd => hk_cell_fit w k' l' dd (ad_axis w pe)⟩
  rintro a T p b ⟨α,I,F,ι,A,ready,all⟩ _ pa
  have base := hk_ready_cell w (ad_axis w pa)
  obtain ⟨S,H,sum,cover,split⟩ := hk_index w ready.1 base.1 ready.2.1 base.2.1
  refine ⟨_,S,H,HKLeft e ι,HKJoin ι e A (HKCell Q e o p),
    hk_ready_join w ready base sum cover split,?_⟩
  intro d z dd
  exact hk_append w cover split base.2.1 (hk_cell_head w) (all d z dd)
    (hk_cell_fit w k' l' dd (ad_axis w pa))

#print axioms hk_aligned
#print axioms hk_append
#print axioms HKSegment
#print axioms hk_segment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
