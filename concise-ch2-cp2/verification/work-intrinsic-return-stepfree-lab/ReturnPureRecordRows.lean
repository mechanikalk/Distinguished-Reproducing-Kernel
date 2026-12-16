import ReturnPureRecordAction

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

/-- A blank input in either slot leaves every output row unchanged. -/
theorem pure_record_neutral (s : Start Q e f o) (a : rf_exact Q A)
    (z : Origin Q x ∨ Origin Q y) :
    ∀ {w u}, rf_action Q A x y w u → SameRow Q w u := by
  have p := s.1.spine
  have r := rf_rule_of p s.from_contact (cx_ab s) a
  have stay {w v} (m : A x y w v) : SameRow Q w v := by
    rcases z with zx|zy
    · exact (a.1 y w).2.1 zx m
    intro k
    obtain ⟨l,b⟩ := rf_take r y x k
    have t := (a.1 x k).2.1 zy b w
    have u : Q w k ↔ Q w l := ⟨fun h => p.symmetric (t.mp (p.symmetric h)),
      fun h => p.symmetric (t.mpr (p.symmetric h))⟩
    exact u.trans (rf_raw (fun _ _ => p.symmetric) r m b).symm
  rintro w u ⟨v,h,b⟩ t
  exact (stay h t).trans (((pure_record_same s (rf_take r x y) stay).mp b t).symm)

/-- Both readouts on the blank row or column have the same unit. -/
theorem pure_record_zero (s : Start Q e f o) (a : rf_exact Q A)
    (zero : Origin Q x ∨ Origin Q y) :
    (rf_value Q A e x y z ↔ z=e) ∧ (rf_partner Q A e x y z ↔ z=e) := by
  have p := s.1.spine
  have r := rf_rule_of p s.from_contact (cx_ab s) a
  have read {t u w} (h : Origin Q t ∨ Origin Q y) :
      rf_reproduce Q (rf_action Q A t y) u w ↔ SameRow Q w u :=
    pure_record_same s (pure_record_pull s a t y).1 (pure_record_neutral s a h)
  have inv {t} (neg : IntrinsicSum Q x t o) : Origin Q t ∨ Origin Q y := by
    rcases zero with zx|zy
    · have eq := (sum_laws p).cancel neg ((sum_laws p).reversible.zero p.origin x).2
        (fun k => ⟨fun h => (p.origin k h).elim, fun h => (zx k h).elim⟩)
      exact .inl (fun k h => p.origin k ((eq k).mp h))
    exact .inr zy
  constructor
  · exact ⟨fun val => p.axis (.inl rfl) ((read zero).mp val),
      fun eq => (read zero).mpr (eq ▸ fun _ => Iff.rfl)⟩
  constructor
  · rintro ⟨t,ct,v⟩
    have h := inv ((rf_cycle_iff p s.from_contact r).mp ct)
    rcases v with ⟨_,m⟩|m
    · exact p.axis (.inl rfl) ((read h).mp m)
    exact p.axis (.inl rfl) (fun k => ((read h).mp m k).symm)
  rintro rfl
  obtain ⟨t,g,_⟩ := (sum_laws p).inverse x
  exact ⟨t,(rf_cycle_iff p s.from_contact r).mpr g,.inr ((read (inv g)).mpr (fun _ => Iff.rfl))⟩

/-- A contact suppresses the unit reading after the second application. -/
theorem pure_record_cut (s : Start Q e f o) (a : rf_exact Q A) (hit : Q x y) :
    ¬ rf_value Q A e x y e := by
  have p := s.1.spine
  have r := rf_rule_of p s.from_contact (cx_ab s) a
  have silent : rf_silent_image Q (rf_action Q A x y) := by
    rintro w k u v ⟨_,_,m⟩ _
    exact rf_null Q (pure_record_blank s (rf_take r x y) (a.2.2 x y hit) m) v w
  exact fun val => p.unit (pure_record_blank s (pure_record_pull s a x y).1 silent val)

/-- The compact reading fails at the opposite unit and the partner
    reading fails at the unit itself. -/
theorem pure_record_live (s : Start Q e f o) (a : rf_exact Q A) :
    (∃ y, ¬ rf_value Q A e e y e) ∧ (∃ y, ¬ rf_partner Q A e e y e) := by
  have p := s.1.spine
  have r := rf_rule_of p s.from_contact (cx_ab s) a
  obtain ⟨j,c,z,_,neg,ce⟩ := s.from_contact
  have law := sum_laws p
  refine ⟨⟨c,pure_record_cut s a (p.symmetric ce)⟩,e,?_⟩
  rintro ⟨t,cy,m⟩
  obtain ⟨b,bc⟩ := sum_full p e c
  have row := law.cancel ((rf_cycle_iff p s.from_contact r).mp cy) bc
    (p.pin z ▸ law.comm neg bc)
  have h := pure_record_cut s a ((row e).mpr ce)
  exact m.elim (fun v => h v.2) h

#print axioms pure_record_neutral
#print axioms pure_record_zero
#print axioms pure_record_cut
#print axioms pure_record_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
