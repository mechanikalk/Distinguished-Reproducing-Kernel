import RHStabilityWeight


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- Two labels, with their own weights as names. Restriction to the
    first label loses triviality of the total character. -/
theorem locality_union (w : rw_marked Q e o f M D P) :
    ∃ (I J : X → Prop), ∃ H G, IndexSum Q o I H ∧ IndexSum Q o J G ∧
      (∀ i, J i → I i) ∧ (∃ i, I i ∧ ¬ J i) ∧ (∀ i, I i → Whole Q e o i) ∧
      H (fun i x => x = i) o ∧ G (fun i x => x = i) e ∧
      WeightTrivial Q e o o ∧ ¬ WeightTrivial Q e o e := by
  obtain ⟨n,he,hn,en,good,bad,_⟩ := locality_opposite w
  have ne : n ≠ e := by
    intro eq
    subst n
    exact am_one_live w (ro_proper w (ro_unit w).1 (ro_unit w).1 en).1
  have one := index_next (α:=e) (index_empty (Q:=Q) (o:=o)) (fun h => h)
  have fresh : ¬ (False ∨ n = e) := fun h => ne (h.resolve_left (fun p => p))
  have two := index_next one fresh
  have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  refine ⟨_,_,_,_,two,one,fun _ h => .inl h,⟨n,.inr rfl,fresh⟩,?_,
    ⟨e,n,⟨o,e,rfl,rfl,z⟩,rfl,en⟩,⟨o,e,rfl,rfl,z⟩,good,bad⟩
  rintro i ((p|rfl)|rfl)
  · exact p.elim
  · exact he
  exact hn

#print axioms locality_union
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
