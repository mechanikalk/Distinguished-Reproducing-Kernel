import ReturnExposureKernel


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

theorem ev_both_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (h : ev_measure Q M e z) :
    (∃ D, Dilation Q D ∧ ev_effect Q M D D) ↔ ∃ a, Times Q e f a a z := by
  constructor
  · rintro ⟨D,d,t⟩
    obtain ⟨a,de⟩ := d.total e
    obtain ⟨w,aa⟩ := p.product (d.ray de) (d.ray de)
    have v := (ev_both p ab m d de aa).mp t
    obtain ⟨_,_,_,un⟩ := ev_uniform p ab m
    exact ⟨a,((un w v).trans (un z h).symm) ▸ aa⟩
  rintro ⟨a,aa⟩
  obtain ⟨_,d,de⟩ := p.moves.dilations _ (product_axes aa).1
  exact ⟨_,d,(ev_both p ab m d de aa).mpr h⟩

theorem ev_from_squares (p : Spine Q e f o) (ab : Abelian Q e f)
    (sq : ∀ a, Radial Q e a → ∃ b, Times Q e f b b a) : ev_shared Q := by
  intro M m
  obtain ⟨z,rz,v,_⟩ := ev_uniform p ab m
  exact (ev_both_iff p ab m v).mpr (sq _ rz)

/-- Each axial target occurs as the observation of a substitution.
    No nonzero restriction is needed. -/
theorem ev_range (p : Spine Q e f o) (ab : Abelian Q e f) (ra : Radial Q e a) :
    ∃ M, ev_pull Q M ∧ ev_measure Q M e a := by
  have m := ev_pull_change p a f
  have sc := ev_scaled_axis p (p.unit_left ra)
  have ar := area_scale_first p (unit_area p) (ev_radial p ra) (ev_radial p ra)
  exact ⟨_,m,(ev_measure_iff p ab m (ev_axis_map p sc f) (ev_mark_map p a f)).mpr ar⟩

theorem ev_square_iff (p : Spine Q e f o) (ab : Abelian Q e f) :
    ev_shared Q ↔ ∀ a, Radial Q e a → ∃ b, Times Q e f b b a := by
  refine ⟨fun h a ra => ?_,ev_from_squares p ab⟩
  obtain ⟨_,m,v⟩ := ev_range p ab ra
  exact (ev_both_iff p ab m v).mp (h _ m)

theorem ev_square_transfer (st : Start Q e f o) (g : Equivalent Q (Links K))
    (r : ReturnsAt K e i o) :
    ev_shared Q ↔ cl_full K := by
  have p := st.1.spine
  have q := r.spine
  have change (a b) := (p.incidence.projective_times p.moves b b a).symm.trans
    ((g.times e b b a).trans (q.incidence.projective_times q.moves b b a))
  apply (ev_square_iff p ((commute_abelian p).mp st.2.1)).trans
  constructor
  · intro h
    apply (cl_iff r).mpr
    apply (script_sign_history_iff r).mpr
    apply script_sign_from_squares r
    intro a ra
    obtain ⟨b,t⟩ := h a ((g.radial _ _).mpr ra)
    exact ⟨b,(change a b).mp t⟩
  intro full a ra
  obtain ⟨b,t⟩ := cl_squares r full a ((g.radial _ _).mp ra)
  exact ⟨b,(change a b).mpr t⟩

theorem ev_lower (h : ev_input Q e o) : ev_shared Q ↔ pj_one Q := by
  obtain ⟨_,st⟩ := ev_forward h
  obtain ⟨_,cell⟩ := pj_cell.mp (ev_upper.mp h)
  obtain ⟨k,_,w,_⟩ := fj_answers cell
  obtain ⟨_,r⟩ := fj_witness k w
  exact (ev_square_transfer st (kp_seen k) r).trans (pj_motion cell).2.2.2.symm

#print axioms ev_both_iff
#print axioms ev_from_squares
#print axioms ev_range
#print axioms ev_square_iff
#print axioms ev_square_transfer
#print axioms ev_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
