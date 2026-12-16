import SignedContactCases
import SignedFaceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- The output that was never tested can be read on exactly the same
    response. Recover the original admission and both output clauses. -/
theorem hs_read_both (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) (d : Equivalent Q (Links K)) :
    rax_admits Q e Z ∧
    ((¬ Q e e ∧ (∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∧
      (∀ x y z, hs_mate K x y z ↔ rf_partner Q Z e x y z)) ∨
     (Q e e ∧ (∀ x y z, hs_mate K x y z ↔ rf_value Q Z e x y z) ∧
      (∀ x y z, K x y z ↔ rf_partner Q Z e x y z))) := by
  have a := (hs_response_admission w p h).mp d
  refine ⟨a,?_⟩
  rcases (hs_channel_raw w p).mp h with ⟨off,k⟩|⟨on,l⟩
  · have s : rax_solution Q e K (rf_partner Q Z e) :=
      rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,Z,a,k,fun _ _ _ => Iff.rfl⟩
    exact .inl ⟨off,k,(hs_mates s).1⟩
  have s : rax_solution Q e (rf_value Q Z e) K :=
    rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,Z,a,fun _ _ _ => Iff.rfl,l⟩
  exact .inr ⟨on,(hs_mates s).2,l⟩

theorem hs_full_observation (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) (d : Equivalent Q (Links K)) :
    (¬ Q e e ∧ Concise.ContactInput.observe Q e K (hs_mate K)) ∨
    (Q e e ∧ Concise.ContactInput.observe Q e (hs_mate K) K) := by
  obtain ⟨a,r⟩ := hs_read_both w p h d
  rcases r with ⟨off,k,l⟩|⟨on,k,l⟩
  · exact .inl ⟨off,(rax_literal w).mpr ⟨Z,a,k,l⟩⟩
  exact .inr ⟨on,(rax_literal w).mpr ⟨Z,a,k,l⟩⟩

/-- Existence of a local response at any recovered unit. Only the
    selected output is inspected in the conclusion. -/
theorem hs_face_channel (h : hs_face K) (u : hs_unit K e) :
    ∃ o f M D P Z, rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_channel (Links K) e o Z K := by
  rcases hs_face_at h u with ⟨off,s⟩|⟨on,s⟩
  · obtain ⟨⟨o,f,M,D,P,w⟩,Z,a,k,_⟩ := rax_recover.mp s
    exact ⟨o,f,M,D,P,Z,w,(a o (ra_origin w)).1,.inl ⟨off,k⟩⟩
  obtain ⟨⟨o,f,M,D,P,w⟩,Z,a,_,l⟩ := rax_recover.mp s
  have p := (a o (ra_origin w)).1
  exact ⟨o,f,M,D,P,Z,w,p,(hs_channel_raw w p).mpr (.inr ⟨on,l⟩)⟩

/-- Starting with the incidence decoded from the very table being
    tested makes the contact equivalence reflexive. No calibration,
    second output, or cycle is supplied on the right. -/
theorem hs_single_channel :
    hs_face K ↔ ∃ e o f M D P Z, rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_channel (Links K) e o Z K := by
  constructor
  · intro h
    obtain ⟨e,u⟩ := hs_face_unit h
    exact ⟨e,hs_face_channel h u⟩
  rintro ⟨e,o,f,M,D,P,Z,w,p,h⟩
  refine ⟨e,⟨o,f,M,D,P,w⟩,?_⟩
  rcases hs_full_observation w p h (fun _ _ => Iff.rfl) with ⟨_,k⟩|⟨_,l⟩
  · exact .inl k
  exact .inr l

/-- The input relation itself can also be tested without specifying
    either the second face or the admission condition. -/
theorem hs_channel_input : Concise.ContactInput.edgeReturn Q ↔
    ∃ K e o f M D P Z, Equivalent Q (Links K) ∧ rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_channel (Links K) e o Z K := by
  constructor
  · intro q
    obtain ⟨K,h,d⟩ := hs_face_input.mp q
    obtain ⟨e,o,f,M,D,P,Z,w,p,r⟩ := hs_single_channel.mp h
    exact ⟨K,e,o,f,M,D,P,Z,d,w,p,r⟩
  rintro ⟨K,e,o,f,M,D,P,Z,d,w,p,r⟩
  exact hs_face_input.mpr ⟨K,hs_single_channel.mpr ⟨e,o,f,M,D,P,Z,w,p,r⟩,d⟩

#print axioms hs_read_both
#print axioms hs_full_observation
#print axioms hs_face_channel
#print axioms hs_single_channel
#print axioms hs_channel_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
