import BAmReturn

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

/-- Require every mark to lie in the same closed family E₀.
    The drops are still over C, which need not be contained in E₀. -/
theorem bsim_order (w : rw_marked Q e o f M D P) {E₀ : X → Prop}
    (old : BUClosed Q e o A B C) (closed : BUClosed Q e o A B E₀)
    (supply : ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
      ∃ z, E₀ z ∧ BUSpan Q e o A B C u z ∧ BUFree Q e o A B C z)
    (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x) (hs : rc_count Q e o s) :
    ∃ F, BVList Q e o A B s F ∧ BPoOrder Q e o A B C F ∧
      ∀ a b, F a b → E₀ a ∧ BUSpan Q e o A B C x a ∧ ¬ C a := by
  refine rc_induct hs (fun i => ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
    ∃ F, BVList Q e o A B i F ∧ BPoOrder Q e o A B C F ∧
      ∀ a b, F a b → E₀ a ∧ BUSpan Q e o A B C u a ∧ ¬ C a) ?_ ?_ x pt free
  · exact fun _ io _ _ _ => ⟨_,bv_empty io,fun _ _ _ _ bad => bad.elim,fun _ _ bad => bad.elim⟩
  intro i j _ ih ij u live fresh
  obtain ⟨v,ev,uv,fv⟩ := supply u live fresh
  have atV := closed.1 v ev
  obtain ⟨z,vz,miss,no⟩ := fv.2 v bu_seed fv.1
  have atZ := (bu_span w old atV).1 z vz
  obtain ⟨F,list,order,sub⟩ := ih z atZ (bu_replace fv vz miss)
  have fresh' : BVFresh Q F v := fun a b ab va =>
    no ((bu_span w old atZ).2.1 a v (sub a b ab).2.1 (am_rev va))
  obtain ⟨y,point⟩ := atV
  refine ⟨_,bv_insert list ij point fresh',
    bpo_insert w old atZ order (fun _ _ ab => (sub _ _ ab).2.1) no,?_⟩
  rintro a b (hit|⟨av,_⟩)
  · obtain ⟨ea,za,ca⟩ := sub a b hit
    exact ⟨ea,bu_nested uv (bu_nested vz za),ca⟩
  exact ⟨closed.2.1 v a ev (am_rev av),(bu_span w old live).2.1 v a uv (am_rev av),
    fun ca => fv.1 (old.2.1 a v ca av)⟩

#print axioms bsim_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
