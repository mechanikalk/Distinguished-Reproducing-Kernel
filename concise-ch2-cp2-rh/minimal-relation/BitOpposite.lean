import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q D M H P : X → X → Prop}
variable {e o f : X} {K L : X → X → X → Prop}

/-- The three locked clauses. This predicate is the target of recovery. -/
def bit_datum (Q : X → X → Prop) : Prop :=
  (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))

/-- A test on one relation. All frame witnesses are bound internally.
    The missing diagonal selects the compact zero level. -/
def bit_compact (D : X → X → Prop) : Prop :=
  ∃ e, rw_at D e ∧ ¬ D e e

/-- Find the opposite of y using blank rows and the directional probe
    conditions of D. The ternary graph below is quantified, never supplied. -/
def bit_turn (D : X → X → Prop) (x y : X) : Prop :=
  ∃ b n, Origin D b ∧ (∃ T, ProbeSum D T ∧ T y n b) ∧ D x n

/-- The existential test agrees with opposition at any blank of a frame. -/
theorem bit_turn_iff (w : rw_marked Q e o f M H P) :
    Equivalent (bit_turn Q) (po_flip Q o) := by
  intro x y
  constructor
  · rintro ⟨b,n,zb,yn,xn⟩
    exact ⟨n,(ag_rows w am_refl am_refl ((am_is_zero w).mp zb)).mp yn,xn⟩
  rintro ⟨n,yn,xn⟩
  exact ⟨o,n,ra_origin w,yn,xn⟩

/-- Changing the sign of the contact level exchanges the two input
    presentations without changing the selected pair of faces. -/
theorem bit_exchange (s : rax_solution Q e K L) :
    rax_solution (bit_turn Q) e K L ∧ (bit_turn Q e e ↔ ¬ Q e e) := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have d := bit_turn_iff w
  exact ⟨rax_solution_iff.mpr (au_criterion.mpr
    (au_transfer d.reverse (hs_flip_fixed w k l))),(d e e).trans (an_flip w).1⟩

/-- Opposite negative and positive levels are read from the same two faces. -/
theorem bit_off (s : rax_solution Q e K L) (off : ¬ Q e e) :
    Equivalent Q (Links K) :=
  ((hs_input_faces s).mp s).resolve_right
    (fun eq => off ((eq e e).mpr (hs_face_order s).2))

theorem bit_levels (s : rax_solution Q e K L) (ee : Q e e) :
    Equivalent (bit_turn Q) (Links K) ∧ Equivalent (bit_turn (bit_turn Q)) Q := by
  obtain ⟨t,switch⟩ := bit_exchange s
  have off : ¬ bit_turn Q e e := fun h => switch.mp h ee
  obtain ⟨u,back⟩ := bit_exchange t
  exact ⟨bit_off t off,fun x y => (unitrow_readback u (back.mpr off) x y).trans
    (unitrow_readback s ee x y).symm⟩

theorem bit_compact_of (s : rax_solution Q e K L) (ee : Q e e) :
    bit_compact (bit_turn Q) := by
  obtain ⟨t,neg⟩ := bit_exchange s
  exact ⟨e,un_support.mpr ⟨K,L,t⟩,fun h => neg.mp h ee⟩

/-- No contact table, unit or operations are provided to this direction. -/
theorem bit_return (valid : bit_compact D) :
    bit_datum (bit_turn D) ∧ Equivalent (bit_turn (bit_turn D)) D := by
  obtain ⟨e,frame,off⟩ := valid
  obtain ⟨K,L,s⟩ := un_support.mp frame
  obtain ⟨t,change⟩ := bit_exchange s
  have ee := change.mpr off
  exact ⟨polar_recover t ee,fun x y => ((bit_levels t ee).1 x y).trans
    ((bit_off s off) x y).symm⟩

#print axioms bit_datum
#print axioms bit_compact
#print axioms bit_turn
#print axioms bit_turn_iff
#print axioms bit_exchange
#print axioms bit_off
#print axioms bit_levels
#print axioms bit_compact_of
#print axioms bit_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
