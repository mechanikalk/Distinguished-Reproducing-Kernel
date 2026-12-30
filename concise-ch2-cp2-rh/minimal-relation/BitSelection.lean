import BitReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q D : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- Exact content of the binary object. There are no distinguished constants.
    All its eligible marks recover the original paired readings. -/
def bit_content (D : X → X → Prop) : Prop :=
  bit_datum (bit_restore D) ∧ Equivalent (bit_turn (bit_restore D)) D ∧
  (∀ Q, bit_from Q D ↔ Equivalent Q (bit_restore D)) ∧
  (∀ e, rw_at D e ↔ bit_restore D e e) ∧
  (∀ e, rw_at D e → bit_readback D (bit_restore D) e) ∧
  bit_minimum (bit_restore D)

/-- This is the direction with no original Q in the input. -/
theorem bit_intrinsic (D : X → X → Prop) : bit_compact D ↔ bit_content D := by
  constructor
  · intro valid
    obtain ⟨datum,src⟩ := bit_reverse valid
    obtain ⟨⟨e,ee⟩,all⟩ := polar_select datum
    obtain ⟨s,_⟩ := all e ee
    refine ⟨datum,((bit_encode _ _).mp src).2.reverse,?_,bit_marks src,
      fun i m => bit_identify src ((bit_marks src i).mp m),bit_min s ee⟩
    intro Q
    exact ⟨fun h => (bit_image D).2.2.1 Q _ h src,fun eq =>
      (bit_decode D Q).mpr ⟨valid,fun x y => (eq x y).trans (bit_restore_iff valid x y)⟩⟩
  intro h
  exact (bit_image D).1.mpr ⟨bit_restore D,(bit_encode _ _).mpr ⟨h.1,h.2.1.reverse⟩⟩

/-- No initial contact, laws or frame are supplied. The identities are
    unconditional. Existence and exact recognition are stated separately. -/
def bit_boundary (D : X → X → Prop) : Prop :=
  bit_returns (bit_restore D) ∧
  ((∃ x y, bit_restore D x y) ↔ bit_datum (bit_restore D)) ∧
  ((∃ e, rw_at D e) ↔ bit_datum (bit_restore D)) ∧
  (bit_compact D ↔ ∃ Q, bit_from Q D) ∧
  (bit_compact D ↔ bit_content D) ∧
  (bit_compact D → bit_datum (bit_turn D) ∧ Equivalent (bit_turn (bit_turn D)) D) ∧
  ((∀ x y, D x y) → ∀ x y, ¬ bit_restore D x y)

theorem bit_boundary_exact (D : X → X → Prop) : bit_boundary D :=
  ⟨bit_total D,bit_one_hit D,bit_positive D,(bit_image D).1,bit_intrinsic D,bit_return,bit_no_blank⟩

/-- All the tests below are consequences of the original input.
    The same bit works for every eligible mark. -/
def bit_result (Q : X → X → Prop) : Prop :=
  let D := bit_turn Q
  bit_compact D ∧ bit_content D ∧ bit_minimum Q ∧
  Equivalent (bit_restore D) Q ∧ Equivalent (bit_turn D) Q ∧
  Equivalent (bit_restore Q) Q ∧
  (∀ R, bit_from Q R ↔ Equivalent R D) ∧
  (∀ e, rw_at D e ↔ Q e e) ∧
  ∀ e, Q e e → bit_readback D Q e ∧
    ∃ K L o, rax_solution Q e K L ∧ Origin Q o ∧
      Equivalent D (bit_trace K) ∧ (∀ x y, D x y ↔ K x y o) ∧
      (∀ x y, Q x y ↔ L x y o)

theorem minimal_relation (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ bit_result Q ∧ ∀ D : X → X → Prop, bit_boundary D := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_,bit_boundary_exact⟩
  obtain ⟨e,ee⟩ := unit
  obtain ⟨s,_⟩ := all e ee
  have valid := bit_compact_of s ee
  have src := (bit_encode Q (bit_turn Q)).mpr ⟨given,fun _ _ => Iff.rfl⟩
  have contents := (bit_intrinsic _).mp valid
  have back := (bit_levels s ee).2
  refine ⟨valid,contents,bit_min s ee,fun x y =>
    (bit_restore_iff valid x y).trans (back x y),back,bit_fixed given,?_,bit_marks src,?_⟩
  · intro R
    exact ⟨fun h => ((bit_encode Q R).mp h).2,fun h => (bit_encode Q R).mpr ⟨given,h⟩⟩
  intro i ii
  obtain ⟨t,_⟩ := all i ii
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp t)
  obtain ⟨_,_,_,trace⟩ := bit_zero t
  have pos := unitrow_readback t ii
  have neg := (bit_levels t ii).1
  obtain ⟨zero,pole⟩ := hs_links_cells w k l
  exact ⟨bit_identify src ii,_,_,o,t,ra_origin w,
    fun x y => (neg x y).trans (trace x y).symm,
    fun x y => (neg x y).trans (zero x y),
    fun x y => (pos x y).trans (pole x y)⟩

/-- A closed nonempty instance of both directions. -/
theorem minimal_relation_model :
    ∃ (X : Type) (Q D : X → X → Prop), bit_datum Q ∧ bit_result Q ∧
      bit_compact D ∧ bit_content D ∧ Equivalent (bit_restore D) Q := by
  obtain ⟨X,Q,e,_,_,ee,s,_⟩ := polar_closed
  have d := polar_recover s ee
  have out := (minimal_relation d).2.1
  exact ⟨X,Q,bit_turn Q,d,out,out.1,out.2.1,out.2.2.2.1⟩

#print axioms bit_content
#print axioms bit_intrinsic
#print axioms bit_boundary
#print axioms bit_boundary_exact
#print axioms bit_result
#print axioms minimal_relation
#print axioms minimal_relation_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
