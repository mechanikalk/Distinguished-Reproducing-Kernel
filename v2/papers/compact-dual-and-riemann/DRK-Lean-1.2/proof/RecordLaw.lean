import MatchOrbit
import FullRecord

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

/-- An output graph determines its constant rows without reference to the
original relation. This lets us compare unit rows across two presentations. -/
theorem record_unit_names (s : rax_solution Q e K L) (s' : rax_solution R i K' L')
    (k : ∀ x y z, K x y z ↔ K' x y z) :
    ∀ a, SameRow Q e a ↔ SameRow R i a := by
  intro a
  apply (hs_common_unit s).1.symm.trans
  apply Iff.trans _ (hs_common_unit s').1
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u,fun x => (k u x a).mp (h x)⟩
  rintro ⟨u,h⟩
  exact ⟨u,fun x => (k u x a).mpr (h x)⟩

/-- Change the names of the two presentations independently. The diagonal
test removes any need to identify their open balls ahead of time. -/
theorem record_operators (m : MatchOrbitLaw Q e o K L) (m' : MatchOrbitLaw R i p K' L')
    (k : ∀ x y z, K x y z ↔ K' x y z) (l : ∀ x y z, L x y z ↔ L' x y z) :
    (∀ U v, MatchedRows Q e o K L U v ↔ MatchedRows R i p K' L' U v) ∧
    ∀ U z, PairedOutputs Q e o K L U z ↔ PairedOutputs R i p K' L' U z := by
  have diag : ∀ U v, MatchedRows Q e o K L U v ↔ MatchedRows R i p K' L' U v := by
    intro U v
    apply (m.1 U v).trans
    apply Iff.trans _ (m'.1 U v).symm
    constructor
    · rintro ⟨x,d,h,a,b⟩
      exact ⟨x,d,h,(k _ _ _).mp a,(l _ _ _).mp b⟩
    rintro ⟨x,d,h,a,b⟩
    exact ⟨x,d,h,(k _ _ _).mpr a,(l _ _ _).mpr b⟩
  refine ⟨diag,?_⟩
  intro U z
  constructor
  · rintro (⟨x,y,a,b,h⟩|⟨x,y,a,b,h⟩)
    · exact .inl ⟨x,y,a,b,(k _ _ _).mp h⟩
    exact .inr ⟨x,y,(diag _ _).mp a,(diag _ _).mp b,(l _ _ _).mp h⟩
  rintro (⟨x,y,a,b,h⟩|⟨x,y,a,b,h⟩)
  · exact .inl ⟨x,y,a,b,(k _ _ _).mpr h⟩
  exact .inr ⟨x,y,(diag _ _).mpr a,(diag _ _).mpr b,(l _ _ _).mpr h⟩

theorem record_transfer {F G : (X → Prop) → X → Prop} {H J : X → Prop}
    (ops : ∀ U z, F U z ↔ G U z) (out : ∀ z, H z ↔ J z) :
    ∀ x y z, thermal_rebuild_trace F H x y z ↔ thermal_rebuild_trace G J x y z :=
  fun _ _ z =>
    ⟨fun h => ⟨(out z).mp h.1,fun U ux uy => (ops U z).mp (h.2 U ux uy)⟩,
     fun h => ⟨(out z).mpr h.1,fun U ux uy => (ops U z).mpr (h.2 U ux uy)⟩⟩

theorem record_step {U V : X → Prop}
    (ops : ∀ W z, PairedOutputs Q e o K L W z ↔ PairedOutputs R i p K' L' W z)
    (sub : ∀ z, U z ↔ V z) :
    ∀ z, PairedOutputs Q e o K L U z ↔ PairedOutputs R i p K' L' V z :=
  fun z => ⟨fun h => (ops V z).mp
      (thermal_pair_map Q e o K L (fun x => (sub x).mp) z h),
    fun h => (ops U z).mpr
      (thermal_pair_map R i p K' L' (fun x => (sub x).mpr) z h)⟩

/-- The four equivalent tests of Theorem B.1. The full record determines
every replacement. The second record also determines all four tests. -/
def RecordComparison (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (R : X → X → Prop) (i p : X) (K' L' : X → X → X → Prop) : Prop :=
  let F := PairedOutputs Q e o K L
  let G := PairedOutputs R i p K' L'
  let T := thermal_rebuild_trace F (ReachedRows Q e o K L)
  let V := thermal_rebuild_trace G (ReachedRows R i p K' L')
  let T₂ := thermal_rebuild_trace F (F (F (SameRow Q e)))
  let V₂ := thermal_rebuild_trace G (G (G (SameRow R i)))
  let marks := Equivalent Q R ∧ SameRow Q e i
  let tables := (∀ x y z, K x y z ↔ K' x y z) ∧ (∀ x y z, L x y z ↔ L' x y z)
  let full := ∀ x y z, T x y z ↔ V x y z
  let second := ∀ x y z, T₂ x y z ↔ V₂ x y z
  (marks ↔ tables) ∧ (tables ↔ full) ∧ (second ↔ marks) ∧
    (full → (∀ U v, MatchedRows Q e o K L U v ↔ MatchedRows R i p K' L' U v) ∧
      (∀ U z, F U z ↔ G U z) ∧ second) ∧
    (second → (∀ z, SameRow Q e z ↔ SameRow R i z) ∧
      (∀ z, SameRow Q o z ↔ SameRow R p z) ∧
      (∃ k, TraceOnlyPair T₂ k ∧ TraceOnlyPair V₂ k) ∧
      ∀ k, TraceOnlyPair T₂ k → ∀ x y, (K x y k ∨ K y x k) ↔ (K' x y k ∨ K' y x k))

/-- Use only the full record to recover the relation by the blank test. -/
theorem record_read (w : rw_marked Q e o f M D P) (ee : Q e e) (s : rax_solution Q e K L)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let T := thermal_rebuild_trace (PairedOutputs Q e o K L) (ReachedRows Q e o K L)
    Equivalent Q (ContactLevel (thermal_rebuild_contact T)) ∧
    (∀ a, (∀ x, T x x a) ↔ SameRow Q e a) := by
  intro T
  obtain ⟨unit,_,links⟩ := thermal_rebuild_detect w ee kc lp
  have restart : rax_solution (thermal_rebuild_contact T) e K L :=
    (hs_input_faces s).mpr (.inl links)
  obtain ⟨loop,again⟩ := axisread_level restart
  exact ⟨fun x y => (unitrow_readback s ee x y).trans
    (unitrow_readback again loop x y).symm,unit⟩

theorem record_second_read (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let F := PairedOutputs Q e o K L
    let T := thermal_rebuild_trace F (F (F (SameRow Q e)))
    (∀ a, (∀ x, T x x a) ↔ SameRow Q e a) ∧
    (∀ b, (∀ z, T b b z → ∀ x, T x x z) ↔ SameRow Q o b) ∧
    (∃ k, TraceOnlyPair T k) ∧
    (∀ k, TraceOnlyPair T k → ∀ x y, T x y k ↔ K x y k ∨ K y x k) := by
  intro F T
  have inc : ∀ z, SameRow Q e z → F (SameRow Q e) z :=
    thermal_pair_unit w kc lp (x:=e) am_refl
  obtain ⟨a,b,_⟩ := (thermal_trace_blank w ee kc lp).1 _ (thermal_pair_map Q e o K L inc)
  refine ⟨a,b,trace_two_label w ee kc lp,?_⟩
  rintro k ⟨⟨_,_,hit⟩,no⟩
  exact thermal_trace_cross w ee kc lp hit.1 no

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
