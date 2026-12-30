import RHNineUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

namespace Nine


variable {s : Bool} {k x y t : Pt}

theorem nine_directions (s : Bool) (k x : Pt) :
    Contact.A (Links (table s)) k x ↔ k=O ∨ x=O ∨ k=x ∨ x=scale .m k := by
  constructor
  · intro h
    rcases Decidable.em (k=O) with rfl|nk
    · exact .inl rfl
    exact .inr (nine_along nk h)
  rintro (rfl|rfl|rfl|rfl)
  · exact .inr (fun ⟨t,a,_⟩ => nine_origin s t a)
  · exact .inr (fun ⟨t,_,a⟩ => nine_origin s t a)
  · exact .inl (fun _ => Iff.rfl)
  exact minus_along s k

theorem nine_faces :
    (∀ k x, Contact.A (Links (table false)) k x ↔ Contact.A (Links (table true)) k x) ∧
    (∀ k x y, E false k x y ↔ E true k x y) ∧
    ¬ Links (table false) I I ∧ Links (table true) I I := by
  refine ⟨fun k x => (nine_directions false k x).trans (nine_directions true k x).symm,?_,
    fun h => (show F.p ≠ F.m from by decide) (nine_link.mp h),nine_link.mpr rfl⟩
  intro k x y
  rcases Decidable.em (k=O) with rfl|nk
  · exact ⟨fun h => (nine_row.mpr (nine_row.mp ((nine_full.mpr rfl) _ _ h))) O,
      fun h => (nine_row.mpr (nine_row.mp ((nine_full.mpr rfl) _ _ h))) O⟩
  exact (nine_read nk).trans (nine_read nk).symm

/-- The comparison read through all line motions is literally the
    comparison recovered through directional agreement. -/
theorem nine_pairing : ent_kernel (Links (table s)) I x y t ↔
    CalValue (CalAxis (E s)) (E s) I O x y t :=
  nine_kernel.trans nine_value.symm

theorem nine_labels (s : Bool) :
    ∀ A B, pmv_pair (Links (table s)) A B → ∀ x y u v, A x u → B y v →
      ∀ z, table s x y z ↔ table s u v z := by
  intro A B p x y u v hx hy z
  have h : entry s u v = entry s x y :=
    congrArg (fun a => axis (plus F.p (signed s a))) (nine_paired p hx hy)
  exact ⟨fun a => a.trans h.symm,fun a => a.trans h⟩

/-- Each table passes the two return tests, the original unit test,
    and all paired label tests. The original geometry fails at every mark. -/
theorem nine_counterexample (s : Bool) :
    (∀ x y, ∃ z, table s x y z ∧ ∀ t, table s x y t → t=z) ∧
    (∀ x z, ConstantRow (table s) x z ↔ x=O ∧ z=I) ∧
    (∀ x, hs_unit (table s) x ↔ x=I) ∧
    (∀ x y, CalRow (E s) x y ↔ x=y) ∧
    (∀ x y z, RecoverFirst (table s) x y z ↔ table false x y z) ∧
    (∀ x y z, RecoverSecond (table s) x y z ↔ table true x y z) ∧
    (∀ x y t, ent_kernel (Links (table s)) I x y t ↔ CalValue (CalAxis (E s)) (E s) I O x y t) ∧
    (∀ A B, pmv_pair (Links (table s)) A B → ∀ x y u v, A x u → B y v →
      ∀ z, table s x y z ↔ table s u v z) ∧
    (∀ e, FrameUnit (Links (table s)) e) ∧
    (∀ e, ¬ FrameAccess (Links (table s)) e) ∧
    ¬ sgl_axis (Links (table s)) I O ∧
    ¬ (∃ a, CalMul (CalAxis (E s)) (E s) I O a a (axis .m)) ∧
    ¬ Concise.ContactInput.rows (Links (table s)) ∧
    ¬ Concise.ContactInput.datum (Links (table s)) :=
  ⟨fun _ _ => ⟨_,rfl,fun _ h => h⟩,fun _ _ => constant_iff, fun _ => nine_unit,
    fun _ _ => nine_row,(nine_exact s).1,(nine_exact s).2,fun _ _ _ => nine_pairing,
    nine_labels s,nine_frame_unit s,nine_no_access s,nine_no_axis s,nine_no_scalar_turn s,
    nine_no_rows s,nine_no_datum s⟩

/-- A literal failure of the converse, with the same recovery operators
    used on the constructed positive model. No admissibility test is
    included in the definition of either operator. -/
theorem nine_converse_fails :
    ¬ (∀ (X : Type) (K L : X → X → X → Prop) (e : X),
       (∀ U, U=K ∨ U=L →
         (∀ x y z, RecoverFirst U x y z ↔ K x y z) ∧
         (∀ x y z, RecoverSecond U x y z ↔ L x y z)) →
       (∀ k x y, Contact.Agree (Links K) k x y ↔ Contact.Agree (Links L) k x y) →
       ¬ Links K e e → Links L e e →
       FrameUnit (Links K) e → FrameUnit (Links L) e →
       Concise.ContactInput.rows (Links K) ∨ Concise.ContactInput.rows (Links L)) := by
  intro claim
  obtain ⟨_,read,off,onL⟩ := nine_faces
  have bad := claim Pt (table false) (table true) I (by
    rintro U (rfl|rfl)
    · exact nine_exact false
    exact nine_exact true) read off onL (nine_frame_unit false I) (nine_frame_unit true I)
  exact bad.elim (nine_no_rows false) (nine_no_rows true)

#print axioms nine_directions
#print axioms nine_faces
#print axioms nine_pairing
#print axioms nine_labels
#print axioms nine_counterexample
#print axioms nine_converse_fails
end Nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
