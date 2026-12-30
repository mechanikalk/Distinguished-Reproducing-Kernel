import HTMiss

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

/-- The two discrepancies along the trial (0,x,0) with the same
    multiplier p on both edges. Only original column readings enter. -/
def HTEdge (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (p : X) {α : Type} (j k : α) (φ ρ : α → X) : Prop :=
  SameRow Q (φ j) o ∧ SameRow Q (ρ j) (φ k) ∧
    ∃ u, PullsColumn Q e o K L p (φ k) u ∧ IntrinsicSum Q u (ρ k) o

/-- The original two-edge test excludes a zero mode. Vanishing of
    the first discrepancy would already force a blank join. -/
theorem ht_edge_nonzero (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F)
    {j k : α} (hj : I j) (cover : ∀ t, I t → t = j ∨ t = k) :
    ¬ GraphNull Q e o K L o I F (HTEdge Q e o K L p j k) := by
  intro null
  obtain ⟨φ,ρ,mode⟩ := hp_mode_iff.mp null
  obtain ⟨_,_,branch⟩ := ht_normalizer (h:=o) w k' l' idx am_zero_left am_zero_left
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 mode
  rcases branch with inv|blank
  · exact am_one_live w ((am_zero w inv).mpr (.inl am_refl))
  obtain ⟨t,ht,live⟩ := mode.2.1
  rcases cover t ht with eq|eq
  · cases eq
    exact live mode.1.1
  cases eq
  exact live (am_trans (am_rev mode.1.2.1) (blank j hj))

/-- For every multiplier, (1,0) misses all inputs and (p,1) misses
    all responses. A zero state and a distinct alternative output
    both survive in the enlarged relation. -/
theorem ht_edge (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rp : Aligned Q e p) :
    ∃ (α : Type) (j k : α) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
      (R : (α → X) → (α → X) → Prop),
      IndexSum Q o I F ∧ ¬ j = k ∧ (∀ t, I t ↔ t = j ∨ t = k) ∧
      (∀ φ ρ, R φ ρ ↔ HTEdge Q e o K L p j k φ ρ) ∧
      (∀ x, ∃ φ ρ, R φ ρ ∧ φ k = x) ∧
      ¬ GraphNull Q e o K L o I F R ∧
      ∃ U V W a b,
        HTEigen Q e o F R o U V ∧ HTAction Q e o F R U W ∧
        HTPair Q e o F W W a ∧ ¬ SameRow Q a o ∧ HTPair Q e o F V W b ∧ SameRow Q b o := by
  let α := X → X → X
  let j : α := fun x _ => x
  let k : α := fun _ y => y
  let χ : α → X := fun t => t e o
  let β : α → X := fun t => t p e
  have agree : ∀ a b : α, a = b → SameRow Q (χ a) (χ b) := by
    intro a b eq
    cases eq
    exact am_refl
  have diff : ¬ j = k := fun eq => am_one_live w (agree j k eq)
  have fst := index_next (Q:=Q) (o:=o) (α:=j) index_empty (fun h => h.elim)
  have idx := index_next (α:=k) fst (fun h =>
    h.elim (fun bad => bad.elim) (fun eq => am_one_live w (agree j k eq.symm)))
  have cover : ∀ t, ((False ∨ t = j) ∨ t = k) ↔ t = j ∨ t = k := by
    intro t
    exact ⟨fun h => h.imp_left (fun g => g.elim (fun bad => bad.elim) id),
      fun h => h.imp_left Or.inr⟩
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  refine ⟨α,j,k,_,_,HTEdge Q e o K L p j k,idx,diff,cover,fun _ _ => Iff.rfl,?_,
    ht_edge_nonzero w k' l' idx (.inl (.inr rfl)) (fun _ => (cover _).mp),?_⟩
  · intro x
    obtain ⟨u,rx,_⟩ := am_total w rr x
    obtain ⟨y,uy,_⟩ := grp.inverse u
    exact ⟨fun t => t o x,fun t => t x y,⟨am_refl,am_refl,u,
      (pulls_column_iff w k' l' pr).mpr rx,uy⟩,rfl⟩
  refine ht_miss (φ:=χ) (ψ:=β) w idx ⟨j,.inl (.inr rfl),am_one_live w⟩
    ⟨k,.inr rfl,am_one_live w⟩ ?_
  rintro φ ρ ⟨first,join,u,col,neg⟩
  have rx := (pulls_column_iff w k' l' pr).mp col
  obtain ⟨a,px,_⟩ := ap_total w p (φ k)
  have eu := (adjoint_pairing w pr (am_one_right w rp) rx).mp px
  obtain ⟨b,eb,_⟩ := ap_total w e (ρ k)
  obtain ⟨c,ab⟩ := grp.reversible.toProbeSum.total a b
  have co := ap_unique w (ah_add_right w eu eb neg ab) (weak_zero w e)
  have low := ap_compat w (weak_zero w e) am_refl (am_rev first) am_refl
  have high := ap_compat w px am_refl (am_rev join) am_refl
  exact ⟨⟨o,o,⟨o,o,rfl,low,(zero o).1⟩,ap_zero w (φ k),(zero o).1⟩,
    ⟨a,b,⟨o,a,rfl,high,(zero a).1⟩,eb,(ag_rows w am_refl am_refl co).mp ab⟩⟩

#print axioms HTEdge
#print axioms ht_edge_nonzero
#print axioms ht_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
