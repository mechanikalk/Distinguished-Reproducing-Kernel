import BYgPack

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Keep the previous list, adjusting its length by row agreement. -/
theorem byg_less (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nd : IntrinsicSum Q n e d)
    (pack : BYgPack Q e o r H C d) : BYgPack Q e o r H C n := by
  obtain ⟨F,list,all⟩ := pack
  refine (list (fun j T => BCeList Q e o r j T ∧
    (IntrinsicSum Q n e j → (∀ a b, T a b → H a b ∧ BZkRead Q e o r C H a) →
      BYgPack Q e o r H C n)) ?_ ?_).2 nd all
  · exact fun _ jo => ⟨fun _ first _ => first _ jo,fun nj => (roc_live w hn nj jo).elim⟩
  rintro i j T x y ⟨prev,_⟩ ij pair new
  refine ⟨fun R first step => step i j T x y (prev R first step) ij pair new,?_⟩
  intro nj seen
  have eq := rc_injective w ij nj am_refl
  have keep := prev (fun l U => ∀ k, SameRow Q l k → BCeList Q e o r k U)
    (fun _ lo _ lk R first _ => first _ (am_trans (am_rev lk) lo))
    (fun a b V u v earlier ab here fresh k bk R first step =>
      step a k V u v (earlier a am_refl R first step)
        ((ag_rows w am_refl am_refl bk).mp ab) here fresh) n eq
  exact ⟨T,keep,fun a b hit => seen a b (.inl hit)⟩

theorem byg_clip (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (gain : BYgGain Q e o r c l H C H') : BYgGain Q e o r c k H C H' := by
  intro n d hn nc nk pack
  obtain ⟨t,nl⟩ := (an_group w).reversible.toProbeSum.total n l
  exact byg_less w (count_add w hn hk nk) (defect_assoc w nk kl nl) (gain n t hn nc nl pack)

#print axioms byg_less
#print axioms byg_clip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
