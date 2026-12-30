import RHReportSilent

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


/-- Point return being fixed supplies the self-test on each live
    direction. A silent answer supplies the very blank needed to
    interpret fixedness, so no blank is named in advance. -/
theorem report_internal (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (kt : Q k t) :
    ∃ v, Contact.A Q k v ∧ Q k v := by
  rcases resolve k k with hit|⟨o,z,same⟩
  · exact hit
  exact (report_silent ((step_fixed z).mp fixed) z
    (fun i ki h => z i ((same i ki).mp h)) t kt).elim

/-- No unit, nonconstant diagonal or common reading is needed to
    recover a representative from a positive test or a blank. -/
theorem report_build (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) :
    ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k) := by
  intro k t x kt
  rcases resolve k x with ⟨s,ks,xs⟩|⟨o,zero,same⟩
  · obtain ⟨v,sv,hit⟩ := report_internal fixed resolve (sym _ _ xs)
    exact ⟨v,report_hit sym gap kt ks xs sv hit⟩
  exact ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),same,
    fun kx => (same k (.inl am_refl)).mp (sym _ _ kx)⟩

/-- Recognition and fixedness coincide without assuming a blank
    when each reading resolves to a hit or an actual blank row. -/
theorem report_fixed (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) :
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) := by
  refine ⟨?_,cancel_fixed⟩
  intro fixed k x
  refine ⟨fun row => ⟨.inl row,fun i _ => row i⟩,?_⟩
  rintro ⟨row|off,same⟩
  · exact row
  have z (j : X) (kj : Q k j) : False := by
    obtain ⟨v,kv,hit⟩ := report_internal fixed resolve kj
    exact off ⟨v,hit,(same v kv).mpr hit⟩
  exact fun i => same i (.inr (fun ⟨t,kt,_⟩ => z t kt))

/-- The converse needs no common reading and no composition law.
    Point comparisons alone give a decision between hit and blank. -/
theorem report_resolve (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x) :
    ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o := by
  have sym := sample_symmetric read
  have p := sample_normal read gap xi miss
  intro k y
  rcases echo_cases sym p xi k with zero|⟨b,kb⟩
  · rcases echo_cases sym p xi y with blank|⟨a,ya⟩
    · exact .inr ⟨y,blank,fun _ _ => Iff.rfl⟩
    exact .inl ⟨a,.inr (fun ⟨t,kt,_⟩ => zero t kt),ya⟩
  obtain ⟨v,kv,yv,_⟩ := read k b y kb
  rcases echo_cases sym p xi v with z|⟨j,vj⟩
  · exact .inr ⟨v,z,yv⟩
  obtain ⟨t,vt,dir,_⟩ := normalize_target sym p vj
  have kt := (dir k).mp kv
  exact .inl ⟨t,kt,(yv t kt).mpr vt⟩

/-- The original reporting requirement is equivalent to the boxed
    point law in this context. The comparison tests are explicit. -/
theorem report_iff (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) :
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :=
  ⟨report_recognize,fun h => report_build sym gap (cancel_fixed h) resolve⟩

#print axioms report_internal
#print axioms report_build
#print axioms report_fixed
#print axioms report_resolve
#print axioms report_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
