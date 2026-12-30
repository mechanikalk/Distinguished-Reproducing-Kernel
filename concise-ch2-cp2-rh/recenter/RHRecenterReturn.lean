import RHRecenterDifference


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
variable {A B C R S T U V W H G : X → X → Prop}

/-- Every ordered pair can be replayed at any start, with all
    and only names of one output row. -/
theorem recenter_replay (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  intro x y u
  obtain ⟨a,xa⟩ := g.reversible.onto x y
  obtain ⟨v,av⟩ := g.reversible.toProbeSum.total a u
  have first := an_swap w xa
  refine ⟨v,(recenter_difference s ee x y u v).mpr ⟨a,first,av⟩,?_⟩
  intro z
  exact ⟨fun h => g.single ((recenter_measure s ee h a).mp first) av,
    fun row => (recenter_difference s ee x y u z).mpr
      ⟨a,first,(ag_rows w am_refl am_refl (am_rev row)).mp av⟩⟩

theorem recenter_row (s : rax_solution Q e K L) (ee : Q e e) :
    PairLink Q t x t k ↔ Contact.Row Q x k := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  constructor
  · intro h
    obtain ⟨_,tx,tk⟩ := (recenter_difference s ee _ _ _ _).mp h
    exact (an_group w).single tx tk
  intro row
  obtain ⟨a,ax⟩ := (an_group w).reversible.onto t x
  exact (recenter_difference s ee _ _ _ _).mpr
    ⟨a,an_swap w ax,an_swap w ((ag_rows w am_refl am_refl row).mp ax)⟩

/-- Point recognition recovered at every base point. -/
theorem recenter_box (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k :=
  fun _ x k => (recenter_row s ee).trans ((cancel_criterion.mp ⟨ee,K,L,s⟩).1 k x)

/-- Replay can also prescribe an arbitrary endpoint, even a blank. -/
theorem recenter_end (s : rax_solution Q e K L) (ee : Q e e)
    (o x y : X) : ∃ a, PairLink Q x y a o := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  obtain ⟨d,xd⟩ := g.reversible.onto x y
  obtain ⟨a,da⟩ := g.reversible.onto d o
  exact ⟨a,(recenter_difference s ee x y a o).mpr ⟨d,an_swap w xd,da⟩⟩

theorem recenter_return (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  apply recenter_split.mpr
  refine ⟨?_,fun _ _ _ => (recenter_row s ee).mp⟩
  intro x y _ _
  obtain ⟨a,link⟩ := recenter_end s ee o x y
  exact ⟨o,a,ra_origin w,link⟩

theorem recenter_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,fun h => normalize_criterion.mpr (recenter_inputs h)⟩
  rintro ⟨ee,K,L,s⟩
  exact ⟨(table_necessary ⟨ee,K,L,s⟩).1,recenter_return s ee⟩

#print axioms recenter_replay
#print axioms recenter_row
#print axioms recenter_box
#print axioms recenter_end
#print axioms recenter_return
#print axioms recenter_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
