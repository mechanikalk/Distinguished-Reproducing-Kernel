import SectorColumns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X I J : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c m n : X}

/-- The generating rule counts representative columns, not witness
    names. Total coverage is part of the witnessed representation. -/
def SectorWordNP (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (J : Type) (R : X → (I → X) → Prop) :=
  ∃ F G, SectorPoly Q e o F ∧ SectorPoly Q e o G ∧ ∀ n, rc_count Q e o n →
    ∃ (c k : X) (V : (I → X) → (J → X) → Prop) (S : (J → X) → Prop), F n c ∧ G n k ∧
      SectorWordTest Q e o L c V ∧ SectorColumns Q e o V k S ∧
      (∀ y, S y) ∧ ∀ x, R n x ↔ ∃ y, V x y

/-- An input diagram remains admissible with a separate word port. -/
theorem sector_word_lift {R : (I → X) → Prop} (find : SectorFind Q e o L n R) :
    SectorWordTest Q e o L n (fun x (_ : J → X) => R x) := by
  refine find (fun k U => SectorWordTest Q e o L k (fun x (_ : J → X) => U x e)) ?_ ?_
  · rintro _ _ count (yes|no)
    · exact sector_leaf count (.inl (fun x _ => yes x e))
    exact sector_leaf count (.inr (fun x _ => no x e))
  rintro _ _ p A B U step ⟨i,rfl⟩ left right yes no
  exact sector_node (p:=fun (x : I → X) _ => x i) step (.inl ⟨i,rfl⟩) left right
    (fun x _ => yes x e) (fun x _ => no x e)

/-- Allow any number of witness coordinates. The bounded quantity is
    the number of different responses as functions of the whole input.
    The forward proof supplies its own cover, even for an empty index. -/
theorem sector_words (w : rw_marked Q e o f M D P)
    (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (J : Type) (R : X → (I → X) → Prop) :
    SectorP Q e o L R ↔ SectorWordNP Q e o L J R := by
  constructor
  · rintro ⟨F,poly,all⟩
    refine ⟨F,fun _ k => SameRow Q e k,poly,
      fun _ const _ _ _ => const e (count_one w),?_⟩
    intro n hn
    obtain ⟨c,cost,find⟩ := all n hn
    let V := fun x (_ : J → X) => R n x
    let u := fun _ : J => o
    let S := fun y => False ∨ ∀ x, V x u ↔ V x y
    have one : SectorColumns Q e o V e S := fun _ start add =>
      add o e _ u start ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact ⟨c,e,V,S,cost,am_refl,sector_word_lift find,one,
      fun _ => .inr (fun _ => Iff.rfl),fun _ => ⟨fun h => ⟨u,h⟩,fun ⟨_,h⟩ => h⟩⟩
  rintro ⟨F,G,hF,hG,all⟩
  let H := fun n d => ∃ c k, F n c ∧ G n k ∧ am_mul Q e o c k d
  have poly : SectorPoly Q e o H := fun C const size plus times =>
    times F G (hF C const size plus times) (hG C const size plus times)
  refine ⟨H,poly,?_⟩
  intro n hn
  obtain ⟨c,k,V,S,hc,hk,test,cols,cover,law⟩ := all n hn
  obtain ⟨d,prod,tree⟩ := sector_column_cost w read test cols
  refine ⟨d,⟨c,k,hc,hk,prod⟩,sector_congr tree ?_⟩
  intro x _
  exact (law x).trans ⟨fun ⟨y,h⟩ => ⟨y,cover y,h⟩,fun ⟨y,_,h⟩ => ⟨y,h⟩⟩

#print axioms SectorWordNP
#print axioms sector_word_lift
#print axioms sector_words
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
