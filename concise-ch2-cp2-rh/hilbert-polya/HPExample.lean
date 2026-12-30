import HPMixed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i : X} {K L : X → X → X → Prop}

/-- One relation, two columns. Each has a live unit input. The first
    response is blank, and the second copies the second input. -/
theorem hp_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
      (R : (α → X) → (α → X) → Prop) (φ ρ ψ σ : α → X) (n : X),
      IndexSum Q o I F ∧ am_mul Q e o i i n ∧ ¬ SameRow Q o n ∧ ¬ SameRow Q i o ∧
      HPMode Q e o K L o I F R φ ρ ∧ HPMode Q e o K L i I F R ψ σ := by
  let α := (X → X → X) → X
  let p : α := fun s => s e o
  let q : α := fun s => s o e
  let x : α → X := fun j => j (fun a _ => a)
  let y : α → X := fun j => j (fun _ b => b)
  let r : α → X := fun _ => o
  let R := fun u v : α → X => (u = x ∧ v = r) ∨ (u = y ∧ v = y)
  have agree : ∀ a b : α, a = b → SameRow Q (y a) (y b) := by
    intro a b eq
    cases eq
    exact am_refl
  have first := index_next (Q:=Q) (o:=o) (α:=p) index_empty (fun h => h.elim)
  have idx := index_next (α:=q) first (fun h =>
    h.elim (fun bad => bad.elim) (fun eq => am_one_live w (agree q p eq)))
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have unit : ap_value Q e o e e e := ap_scalar w am_unit
  obtain ⟨n,en,ii⟩ := hi
  have rn := am_closed w ii (ad_axis w ii)
  have diff := fun eq : SameRow Q o n =>
    am_one_live w ((rc_add_zero w (am_rev eq)).mp en)
  have low : ∀ a b c, GraphPair Q e o K L o o a b c o := by
    intro a b c
    obtain ⟨m,pair,_⟩ := ap_total w a c
    exact (graph_pair_iff w k' l' am_zero_left (ap_zero w b) pair am_zero_left).mpr zero
  have high : ∀ a b, GraphPair Q e o K L i o o a b o := by
    intro a b
    exact (graph_pair_iff w k' l' ii (ap_zero w a) (ap_zero w b) (am_zero_right w rn)).mpr zero
  have off := (graph_pair_iff w k' l' ii (weak_zero w e) (weak_zero w e)
    (am_zero_right w rn)).mpr zero
  have diag := (graph_pair_iff w k' l' ii unit unit (am_one_right w rn)).mpr en
  refine ⟨α,_,_,R,x,r,y,y,n,idx,ii,diff,
    fun eq => diff (am_rev ((am_zero w ii).mpr (.inl eq))),
    ⟨.inl ⟨rfl,rfl⟩,⟨p,.inl (.inr rfl),am_one_live w⟩,?_⟩,
    ⟨.inr ⟨rfl,rfl⟩,⟨q,.inr rfl,am_one_live w⟩,?_⟩⟩
  · intro u v _
    exact ⟨o,o,⟨o,o,rfl,low e (v p) (u p),zero⟩,low o (v q) (u q),zero⟩
  rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨o,o,⟨o,o,rfl,high o e,zero⟩,off,zero⟩
  exact ⟨o,o,⟨o,o,rfl,high o o,zero⟩,diag,zero⟩

#print axioms hp_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
