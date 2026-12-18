import RHActRecover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- In either face a link means that the whole action of the
    cell is zero. This expresses the link without any unit. -/
theorem act_links (s : rax_solution Q e K L) (x y : X) :
    (Links K x y ↔ (∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ Origin Q z)) ∧
    (Links L x y ↔ (∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔ Origin Q z)) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := ra_origin w
  have vanishes (p z : X) : am_mul Q e o o p z ↔ Origin Q z :=
    ⟨fun h => (am_is_zero w).mpr ((am_zero w h).mpr (.inl am_refl)),
      fun h => .inl ⟨am_refl,(am_is_zero w).mp h⟩⟩
  obtain ⟨first,second⟩ := hs_links_cells w k l
  constructor
  · apply (first x y).trans
    refine ⟨?_,fun h => (act_read s x y o).1.mp ((h e o).mpr zero)⟩
    intro ko p z
    exact (act_cell s zero x y p z).1.trans
      ((act_apply w (compact_entries w k).2.1 ko).trans (vanishes p z))
  apply (second x y).trans
  refine ⟨?_,fun h => (act_read s x y o).2.mp ((h e o).mpr zero)⟩
  intro lo p z
  exact (act_cell s zero x y p z).2.trans
    ((act_apply w (partner_entries w l).2.1 lo).trans (vanishes p z))

/-- The zero relations of the two faces are individually fixed,
    even when the two units represent distinct rows. -/
theorem act_same_links (s : rax_solution Q e K L) (t : rax_solution Q i U V) :
    Equivalent (Links K) (Links U) ∧ Equivalent (Links L) (Links V) :=
  ⟨fun x y => (act_links s x y).1.trans (act_links t x y).1.symm,
    fun x y => (act_links s x y).2.trans (act_links t x y).2.symm⟩

/-- For either input sign the correct unit locus is the zero
    diagonal of the partner action. -/
theorem act_locus (s : rax_solution Q e K L) :
    (∃ U V, rax_solution Q i U V) ↔ Links L i i := by
  constructor
  · rintro ⟨U,V,t⟩
    exact ((act_same_links s t).2 i i).mpr (hs_face_order t).2
  intro hit
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  apply (act_unit s (ra_origin w)).mpr
  rcases au_pair w k l with h|h
  · obtain ⟨n,ni,contact⟩ := (h.2 i i).mpr hit
    exact .inr ⟨n,ni,w.1 _ _ contact⟩
  exact .inl ((h.1 i i).mpr hit)

/-- No unit, blank or sign must be selected before asking which
    marked graphs are solutions. This includes the converse. -/
theorem act_all (s : rax_solution Q e K L) :
    ∀ i U V, rax_solution Q i U V ↔
    (∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) i i p z ↔ Origin Q z) ∧
    (∀ x y a, U x y a ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y i a) ∧
    (∀ x y a, V x y a ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y i a) := by
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro i U V
  have test := ((act_unit (i:=i) s (ra_origin w)).symm.trans
    (act_locus s)).trans (act_links s i i).2
  exact (act_criterion s (ra_origin w)).trans (and_congr test Iff.rfl)

/-- A unit can be moved to a genuinely different row on its axis.
    Both settings have the same zero loci but give different graphs. -/
theorem act_two (s : rax_solution Q e K L) :
    ∃ i U V, rax_solution Q i U V ∧ ¬ Contact.Row Q e i ∧
    (DistinctAxis Q e → DistinctAxis Q i) ∧
    Equivalent (Links K) (Links U) ∧ Equivalent (Links L) (Links V) ∧
    ¬ ((∀ x y a, K x y a ↔ U x y a) ∧ (∀ x y a, L x y a ↔ V x y a)) := by
  obtain ⟨i,U,V,t,ne,pin,no⟩ := act_opposite s
  have links := act_same_links s t
  exact ⟨i,U,V,t,ne,pin,links.1,links.2,no⟩

#print axioms act_links
#print axioms act_same_links
#print axioms act_locus
#print axioms act_all
#print axioms act_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
