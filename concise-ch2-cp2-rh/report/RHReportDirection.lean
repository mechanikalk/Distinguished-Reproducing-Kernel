import RHSampleMeasurements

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


/-- Disjoint comparison already identifies the live directions.
    Neither representation nor normalization occurs here. -/
theorem report_direction (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (kt : Q k t) (ks : Contact.A Q k s) (si : Q s i) (j : X) :
    Contact.A Q k j ↔ Contact.A Q s j := by
  rcases ks with same|off
  · exact ⟨fun kj => local_incidence (frame_direction.mpr
        (am_along (frame_direction.mp (local_incidence kj)) (am_rev same))),
      fun sj => local_incidence (frame_direction.mpr
        (am_along (frame_direction.mp (local_incidence sj)) same))⟩
  obtain ⟨a,sa,ak,_⟩ := sample_twice sym gap kt si off
  have h := (sa.1 j).trans (ak.1 j)
  exact ⟨fun kj => local_incidence (h.mpr (local_incidence kj)),
    fun sj => local_incidence (h.mp (local_incidence sj))⟩

/-- Once two rows meet at a test, that test decides their entire
    reading along its direction. -/
theorem report_agree (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (kt : Q k t) (ks : Contact.A Q k s)
    (xs : Q x s) (vs : Q v s) : Contact.Agree Q k x v := by
  have h := (frame_directional sym).mpr (rb_shift_meet sym xs vs)
  exact fun i ki => h i ((report_direction sym gap kt ks (sym _ _ xs) i).mp ki)

/-- At a live reference, any two representatives of a reading are
    the same row. To compare at j, use the live one of the two rows.
    The proof does not need a decision between blank and live. -/
theorem report_unique (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (kt : Q k t) (ka : Contact.A Q k a) (kb : Contact.A Q k b)
    (same : Contact.Agree Q k a b) : Contact.Row Q a b := by
  have go {p q j : X} (kp : Contact.A Q k p) (kq : Contact.A Q k q)
      (read : Contact.Agree Q k p q) (pj : Q p j) : Q q j := by
    have h := report_direction sym gap kt kp pj
    have qp := (point p q).mpr ⟨(h q).mp kq,fun i pi => (read i ((h i).mpr pi)).symm⟩
    exact (qp j).mpr pj
  exact fun _ => ⟨go ka kb same,go kb ka (fun _ ki => (same _ ki).symm)⟩

/-- The previous reporting rule already implies point recognition.
    No gap or unit assumption is needed in this direction. -/
theorem report_recognize (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun row => ⟨.inl row,fun i _ => row i⟩,?_⟩
  rintro ⟨row|off,same⟩
  · exact row
  have blank (j : X) (kj : Q k j) : False := by
    obtain ⟨v,kv,hit⟩ := sample_target read kj
    exact off ⟨v,hit,(same v kv).mpr hit⟩
  exact fun i => same i (.inr (fun ⟨j,kj,_⟩ => blank j kj))

#print axioms report_direction
#print axioms report_agree
#print axioms report_unique
#print axioms report_recognize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
