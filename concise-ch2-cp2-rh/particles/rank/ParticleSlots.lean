import ParticlePlaneTerms

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop} {K : X → X → X → Prop}
variable {e o f a b c d i j k r t : X}

/-- Each nonblank coordinate must have a projection report at its
    index. A reported index may still carry a blank coordinate. -/
def ReportSlots (Q : X → X → Prop) (e o r t j a b c d : X) : Prop :=
  (¬ SameRow Q a o → ShellProjection Q e o j o) ∧
  (¬ SameRow Q b o → ShellProjection Q e o j e) ∧
  (¬ SameRow Q c o → ShellProjection Q e o j r) ∧
  (¬ SameRow Q d o → ShellProjection Q e o j t)

/-- Determine the blank coordinates required by each shell from
    its measured range of count reports. -/
theorem particle_slots (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    (SameRow Q j o → (ReportSlots Q e o r t j a b c d ↔ SameRow Q b o ∧ SameRow Q c o ∧ SameRow Q d o)) ∧
    (SameRow Q j e → (ReportSlots Q e o r t j a b c d ↔ SameRow Q c o ∧ SameRow Q d o)) ∧
    (SameRow Q j r → (ReportSlots Q e o r t j a b c d ↔ SameRow Q d o)) ∧
    (SameRow Q j t → ReportSlots Q e o r t j a b c d) := by
  have seen : ∀ {m h i}, rc_count Q e o m → IntrinsicSum Q m e h → SameRow Q j m →
      rc_count Q e o i → ro_less Q e o i h → ShellProjection Q e o j i := by
    intro m h i cm mh jm ci ih
    have jh := (ag_rows w jm am_refl am_refl).mpr mh
    exact (thermal_projection_count w (count_move w cm (am_rev jm)) ci (an_swap w jh)).1.mpr ih
  have blank : ∀ {m i p}, SameRow Q j m → ro_less Q e o m i →
      (¬ SameRow Q p o → ShellProjection Q e o j i) → SameRow Q p o := by
    intro m i p jm mi test
    apply (ro_cases w p).resolve_right
    intro live
    have ij := ((thermal_projection_iff w).mp (test live)).2
    exact ro_strict w (thermal_le_lt w ij (ro_lt_rows w mi (am_rev jm) am_refl)) am_refl
  have one := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have co : rc_count Q e o o := rc_null am_refl
  have ce := count_one w
  have cr := rc_succ ce two
  have ct := rc_succ cr three
  have oe := roc_next w one
  have er := roc_next w two
  have rt := roc_next w three
  have tk := roc_next w four
  have or' := ro_trans w oe er
  have et := ro_trans w er rt
  have ot := ro_trans w or' rt
  refine ⟨?_,?_,?_,?_⟩
  · intro jo
    constructor
    · rintro ⟨_,b',c',d'⟩
      exact ⟨blank jo oe b',blank jo or' c',blank jo ot d'⟩
    rintro ⟨bo,co',do'⟩
    exact ⟨fun _ => seen co one jo co oe,fun nb => (nb bo).elim,
      fun nc => (nc co').elim,fun nd => (nd do').elim⟩
  · intro je
    constructor
    · rintro ⟨_,_,c',d'⟩
      exact ⟨blank je er c',blank je et d'⟩
    rintro ⟨co',do'⟩
    exact ⟨fun _ => seen ce two je co or',fun _ => seen ce two je ce er,
      fun nc => (nc co').elim,fun nd => (nd do').elim⟩
  · intro jr
    exact ⟨fun slots => blank jr rt slots.2.2.2,fun dz =>
      ⟨fun _ => seen cr three jr co ot,fun _ => seen cr three jr ce et,
        fun _ => seen cr three jr cr rt,fun nd => (nd dz).elim⟩⟩
  intro jt
  exact ⟨fun _ => seen ct four jt co (ro_trans w ot tk),
    fun _ => seen ct four jt ce (ro_trans w et tk),
    fun _ => seen ct four jt cr (ro_trans w rt tk),fun _ => seen ct four jt ct tk⟩

/-- Every count reported on an observed section order is itself
    one of the four observed orders. -/
theorem particle_slot_index (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (ci : rc_count Q e o i) (report : ShellProjection Q e o j i) :
    SameRow Q i o ∨ SameRow Q i e ∨ SameRow Q i r ∨ SameRow Q i t := by
  have jk := ((particle_order_range w kc two three four).mp order).2
  have ik := thermal_le_lt w ((thermal_projection_iff w).mp report).2 jk
  exact (particle_spectrum w kc two three).mp ((particle_order_range w kc two three four).mpr ⟨ci,ik⟩)

#print axioms ReportSlots
#print axioms particle_slots
#print axioms particle_slot_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
