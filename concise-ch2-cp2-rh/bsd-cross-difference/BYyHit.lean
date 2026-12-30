import BYyChange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At the first multiple of the prime, the full depth is visible
    directly as the difference of two marked readings. -/
def BYyHit (Q : X → X → Prop) (e o A B p k : X) (F G : X → X → Prop) : Prop :=
  ∃ a b, BMvRead Q e o A B p k (fun _ _ => False) G p a ∧
    BMvRead Q e o A B p k F G p b ∧ IntrinsicSum Q b k a

theorem byy_hit (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (out : BOData Q e o H)
    (empty : ∀ δ, BYyChange Q e o A B p k (fun _ _ => False) G H p δ ↔ SameRow Q δ k)
    (both : ∀ δ, BYyChange Q e o A B p k F G H p δ ↔ SameRow Q δ q) :
    BYyHit Q e o A B p k F G ↔ SameRow Q q o := by
  have totals := bo_sum_data w (bo_sum_data w out)
  have grp := an_group w
  constructor
  · rintro ⟨a,b,orig,marked,bk⟩
    obtain ⟨v,hv⟩ := totals.1 p hp.1 hp.2.1
    obtain ⟨δ,vd⟩ := grp.reversible.onto v a
    have dk := (empty δ).mp ⟨a,v,orig,hv,vd⟩
    have vk := (ag_rows w am_refl dk am_refl).mp vd
    have vb := grp.cancel (an_swap w vk) (an_swap w bk) am_refl
    exact am_rev ((both o).mp ⟨b,v,marked,hv,(rc_add_zero w am_refl).mpr vb⟩)
  intro qo
  obtain ⟨a,u,orig,hu,uk⟩ := (empty k).mpr am_refl
  obtain ⟨b,v,marked,hv,vo⟩ := (both o).mpr (am_rev qo)
  have uv := totals.2.2 p p u v hp.1 hp.2.1 am_refl hu hv
  have vb := (rc_add_zero w am_refl).mp vo
  exact ⟨a,b,orig,marked,(ag_rows w (am_trans uv vb) am_refl am_refl).mp uk⟩

#print axioms BYyHit
#print axioms byy_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
