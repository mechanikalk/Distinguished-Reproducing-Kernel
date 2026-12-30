import BPoExtract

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Any two different marks are separated by a failure of recovery
    over the original family. No size or prime condition occurs here. -/
def BPoOrder (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (F : X → X → Prop) : Prop :=
  ∀ a b u v, F a b → F u v → ¬ SameRow Q a u →
    ¬ (BUSpan Q e o A B C a u ∧ BUSpan Q e o A B C u a)

theorem bpo_insert (w : rw_marked Q e o f M D P)
    (old : BUClosed Q e o A B C) (live : BULive Q e o A B z)
    (order : BPoOrder Q e o A B C F) (inside : ∀ a b, F a b → BUSpan Q e o A B C z a)
    (no : ¬ BUSpan Q e o A B C z x) : BPoOrder Q e o A B C (BVInsert Q F x y) := by
  have miss : ∀ a b u, F a b → SameRow Q u x → ¬ BUSpan Q e o A B C a u :=
    fun a b u ab ux au => no
      ((bu_span w old live).2.1 u x (bu_nested (inside a b ab) au) ux)
  rintro a b u v (ab|⟨ax,_⟩) (uv|⟨ux,_⟩) ne ⟨au,ua⟩
  · exact order a b u v ab uv ne ⟨au,ua⟩
  · exact miss a b u ab ux au
  · exact miss u v a uv ax ua
  exact ne (am_trans ax (am_rev ux))

/-- Keep the strict drops used to supply arbitrarily many marks.
    A return chord through the old family would contradict their order. -/
theorem bpo_order (w : rw_marked Q e o f M D P)
    (old : BUClosed Q e o A B C) (pt : BULive Q e o A B x)
    (free : BUFree Q e o A B C x) (hs : rc_count Q e o s) :
    ∃ F, BVList Q e o A B s F ∧ BPoOrder Q e o A B C F ∧
      ∀ a b, F a b → BUSpan Q e o A B C x a ∧ ¬ C a := by
  refine rc_induct hs (fun i => ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
    ∃ F, BVList Q e o A B i F ∧ BPoOrder Q e o A B C F ∧
      ∀ a b, F a b → BUSpan Q e o A B C u a ∧ ¬ C a) ?_ ?_ x pt free
  · exact fun _ io _ _ _ => ⟨_,bv_empty io,fun _ _ _ _ bad => bad.elim,fun _ _ bad => bad.elim⟩
  intro i j _ ih ij u live fresh
  have closed := bu_span w old live
  obtain ⟨z,uz,miss,no⟩ := fresh.2 u bu_seed fresh.1
  have atZ := closed.1 z uz
  obtain ⟨F,list,order,sub⟩ := ih z atZ (bu_replace fresh uz miss)
  have fresh' : BVFresh Q F u := fun a b ab ua =>
    no ((bu_span w old atZ).2.1 a u (sub a b ab).1 (am_rev ua))
  obtain ⟨v,point⟩ := live
  refine ⟨_,bv_insert list ij point fresh',
    bpo_insert w old atZ order (fun _ _ ab => (sub _ _ ab).1) no,?_⟩
  rintro a b (hit|⟨au,_⟩)
  · exact ⟨bu_nested uz (sub a b hit).1,(sub a b hit).2⟩
  exact ⟨closed.2.1 u a bu_seed (am_rev au),fun ca => fresh.1 (old.2.1 a u ca au)⟩

#print axioms BPoOrder
#print axioms bpo_insert
#print axioms bpo_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
