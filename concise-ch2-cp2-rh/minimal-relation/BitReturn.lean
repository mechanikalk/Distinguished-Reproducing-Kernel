import BitAdjoint
import BitMinimum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q D : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- On an original contact table the same purely relational decoder
    returns that table itself. -/
theorem bit_fixed (valid : bit_datum Q) : Equivalent (bit_restore Q) Q := by
  obtain ⟨⟨e,ee⟩,all⟩ := polar_select valid
  obtain ⟨s,_⟩ := all e ee
  intro x y
  constructor
  · rintro ⟨i,frame,test⟩
    obtain ⟨U,V,t⟩ := un_support.mp frame
    have ii : Q i i := by
      obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
      exact (ap_contact (un_norm w frame)).mpr ee
    exact (bit_reference t ii x y).mp test
  exact fun h => ⟨e,un_support.mpr ⟨_,_,s⟩,(bit_reference s ee x y).mpr h⟩

/-- Starting with the bit alone, the decoded table is a genuine original
    datum, and the bit is its compact trace. -/
theorem bit_reverse (valid : bit_compact D) :
    bit_datum (bit_restore D) ∧ bit_from (bit_restore D) D := by
  have src := (bit_decode D (bit_restore D)).mpr ⟨valid,bit_restore_iff valid⟩
  exact ⟨((bit_encode _ _).mp src).1,src⟩

/-- The only obstruction to nonemptiness of the decoded table is the
    absence of a relational frame. The sign is immaterial here. -/
theorem bit_positive (D : X → X → Prop) :
    (∃ e, rw_at D e) ↔ bit_datum (bit_restore D) := by
  constructor
  · rintro ⟨e,frame⟩
    obtain ⟨K,L,s⟩ := un_support.mp frame
    obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    rcases rt_decide w with ee|off
    · have eq := bit_fixed (polar_recover s ee)
      have sol : rax_solution (bit_restore D) e K L :=
        (hs_input_faces s).mpr (.inr (fun x y => (eq x y).trans (unitrow_readback s ee x y)))
      exact polar_recover sol ((eq e e).mpr ee)
    exact (bit_reverse ⟨e,frame,off⟩).1
  intro h
  obtain ⟨_,_,e,frame,_⟩ := h.1
  exact ⟨e,frame⟩

theorem bit_one_hit (D : X → X → Prop) :
    (∃ x y, bit_restore D x y) ↔ bit_datum (bit_restore D) := by
  refine ⟨?_,fun d => d.1⟩
  rintro ⟨_,_,e,frame,_⟩
  exact (bit_positive D).mp ⟨e,frame⟩

/-- Both original return identities hold on the decoded output of
    every binary relation, even if it has no admissible reference cell. -/
def bit_returns (Q : X → X → Prop) : Prop :=
  (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))

theorem bit_total (D : X → X → Prop) : bit_returns (bit_restore D) := by
  constructor
  · intro x k t
    constructor
    · intro h
      exact (((bit_one_hit D).mp ⟨k,t,h⟩).2.1 x k t).mp h
    rintro ⟨o,d,z,zo,h,g,tz⟩
    exact (((bit_one_hit D).mp ⟨t,z,tz⟩).2.1 x k t).mpr ⟨o,d,z,zo,h,g,tz⟩
  intro e x ee ax
  exact ((bit_one_hit D).mp ⟨e,e,ee⟩).2.2 e x ee ax

/-- A nonempty input by itself cannot ensure nonempty output. A total
    relation on an inhabited carrier has no blank for a frame. -/
theorem bit_no_blank (all : ∀ x y, D x y) (x y : X) : ¬ bit_restore D x y := by
  rintro ⟨_,⟨o,_,_,_,_,w⟩,_⟩
  exact ra_origin w o (all o o)

#print axioms bit_fixed
#print axioms bit_reverse
#print axioms bit_positive
#print axioms bit_one_hit
#print axioms bit_returns
#print axioms bit_total
#print axioms bit_no_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
