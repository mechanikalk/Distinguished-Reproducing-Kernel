import SignedDiagCommute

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Reflect across the first axis. Commutation implies that any
    image of a fixed point is again fixed up to its incidence row. -/
theorem sd_symmetry_axis (r : ReturnsAt K e f o) (sym : sd_commutes K M)
    (rx : Radial (Links K) e x) (xy : M x y) : Radial (Links K) e y := by
  obtain ⟨D,d,fix,axis⟩ := axis_reflection r.spine
  obtain ⟨v,dv⟩ := d.1 y
  have tr := (r.source.transport_probes D).mpr d
  exact axis y v dv (sd_commute_rows r (sym D tr xy (fix x rx) dv xy))

/-- Move any chosen input to the first axis and transport the
    reflection calculation back. This derives the line action. -/
theorem sd_symmetry_line (r : ReturnsAt K e f o) (cm : Covers M) (sym : sd_commutes K M)
    (zero : ∀ {x y}, M x y → (Origin (Links K) x ↔ Origin (Links K) y)) :
    LineMotion (Links K) M := by
  have p := r.spine
  refine ⟨cm.1,cm.2,?_⟩
  intro x y xy k
  obtain ⟨D,u,d,dx,ru,_⟩ := axes_move p r.source.diagonal.1.contact x
  have tr := (r.source.transport_probes D).mpr ((probe_form_iff p).mpr d)
  have br := Transport.links tr
  rcases p.split ru with null|live
  · have xo := (br.origin dx).mpr null
    have eq := (p.pin xo).trans (p.pin ((zero xy).mp xo)).symm
    exact eq ▸ Iff.rfl
  obtain ⟨v,dy⟩ := tr.1 y
  obtain ⟨w,mu⟩ := cm.1 u
  have rw := sd_symmetry_axis r sym ru mu
  have row := sd_commute_rows r (sym D tr xy dx dy mu)
  have aligned : Aligned (Links K) x y := four_aligned br.flip dx dy
    ⟨w,(p.pencil ru live w).mpr rw,fun i => (row i).symm⟩
  have nx : ¬ Origin (Links K) x := fun z => live ((br.origin dx).mp z)
  rcases (total_orbit r.datum nx).mp aligned with h|⟨_,_,m,a⟩
  · exact (nx ((zero xy).mpr (h.symm ▸ p.origin))).elim
  exact m.1.2.2 a k

/-- The two motions need only cover the carrier, conserve table
    labels in one order and commute on the first leg. Commutation
    on the other leg, reversal and both line laws follow. -/
theorem sd_symmetry_iff (r : ReturnsAt K e f o) :
    LinkedPair K M N ↔ Covers M ∧ Covers N ∧ sd_commutes K M ∧
      ∀ {x y u v}, M x u → N y v → ∀ d, K x y d ↔ K u v d := by
  constructor
  · intro m
    exact ⟨⟨m.1.1,m.1.2.1⟩,⟨m.2.1.1,m.2.1.2.1⟩,sd_commute_linked r m,
      fun a b d => (m.2.2 a b d).1⟩
  rintro ⟨cm,cn,sym,h⟩
  have rev {x y u v} (a : N x u) (b : M y v) := sd_commute_transpose r (h b a)
  have other := sd_commute_other r cm sym h
  exact ⟨sd_symmetry_line r cm sym (fun a => sd_commute_origin r cn h a),
    sd_symmetry_line r cn other (fun a => sd_commute_origin r cm rev a),
    fun a b d => ⟨h a b d,rev b a d⟩⟩

#print axioms sd_symmetry_axis
#print axioms sd_symmetry_line
#print axioms sd_symmetry_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
