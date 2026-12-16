import NativeHomogeneousIndex
import NativeHomogeneousDecode

/-! Either projection measures both signs and the very same arithmetic used in the variable-length construction. Reapplying the full transformation returns the original labelling. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure MeasuredSolution (Q : X → X → Prop) (e f o : X) : Prop where
  arithmetic : ShearArithmetic Q e f
  duration : ∃ h j t, SpreadWidth Q e f o h j t
  responses : Partners (SpreadKernel Q e f o) (SpreadPartner Q e f o) e f o
  stable : JointTest (SpreadKernel Q e f o) e f o
  edges : Equivalent Q (KernelEdges (SpreadKernel Q e f o))
  symmetry : RadialInvariance Q
  readings : ∀ A, ShearGraph Q e f o A →
    ShearDecoder A Q e f o ∧ Agree (TableReturn A) A ∧
      Agree (GraphKernel A true) (SpreadKernel Q e f o) ∧
      Agree (GraphKernel A false) (SpreadPartner Q e f o)
  uniqueness : ∀ K i j, JointTest K e i j → Equivalent Q (KernelEdges K) →
    o=j ∧ Agree K (SpreadKernel Q e f o)
  orientation : ∀ i, PhaseImage Q e i ↔
    (CoordinateRecovery Q e f o i ∧ ∀ A, ShearGraph Q e f o A → CoordinatePlane A Q e f o i)

theorem spread_bootstrap (g : MeasuredPlane Q e f o) : MeasuredSolution Q e f o := by
  have d := measured_iff.mp g
  have p := d.1.geometry
  have v := (spread_reconstruct g).both
  have rows {A} : ShearGraph Q e f o A → RowGraph Q e f o A :=
    (shear_graph p.spine p.anchor ((dilation_abelian p.spine p.anchor).mp d.2)).mp
  refine ⟨g.arithmetic,measured_width g,spread_pair g,(spread_repeat g).1,v.1,
    (invariant_datum.mpr d).2,?_,fun _ _ _ => spread_unique g,?_⟩
  · intro A r
    have l := rows r
    exact ⟨shear_decoder g r,projection_return p l,
      fun x y z => (graph_kernel p l true x y z).trans (v.2.1 x y z).symm,
      fun x y z => (graph_kernel p l false x y z).trans (v.2.2 x y z).symm⟩
  intro i
  refine ⟨fun t => ?_,fun s => (measured_coordinates.mpr s.1).2⟩
  have coord := measured_coordinates.mp ⟨g,t⟩
  exact ⟨coord,fun _ r => coord.coordinates _ (rows r)⟩

theorem measured_solution : MeasuredPlane Q e f o ↔ MeasuredSolution Q e f o :=
  ⟨spread_bootstrap,fun g => measured_iff.mpr
    (move_tests g.stable.tests g.edges.reverse)⟩

theorem joint_spread_recovery (k : JointTest K e f o) :
    let Q := KernelEdges K
    MeasuredSolution Q e f o ∧ Agree K (SpreadKernel Q e f o) ∧
      CalibratedColumn Q K e ∧ PreservesKernel Q K ∧
      ∀ A, ShearGraph Q e f o A → Agree K (GraphKernel A true) := by
  have t := joint_measured.mp k
  have g := spread_bootstrap t.incidence
  have h := measured_frame.mp t
  have u := (g.uniqueness K f o k (fun _ _ => Iff.rfl)).2
  exact ⟨g,u,h.calibrate,(homogeneous_returns h).2,
    fun A r x y z => (u x y z).trans ((g.readings A r).2.2.1 x y z).symm⟩

theorem measured_symmetry (p : PlaneTests Q e f o) :
    GeometricReturn Q e f o ↔ RadialInvariance Q := by
  have iff := (measured_iff (Q:=Q) (e:=e) (f:=f) (o:=o)).trans invariant_datum.symm
  exact ⟨fun r => (iff.mp ⟨loose_of_plane p,r⟩).2,fun r => (iff.mpr ⟨p,r⟩).2⟩

#print axioms MeasuredSolution
#print axioms spread_bootstrap
#print axioms measured_solution
#print axioms joint_spread_recovery
#print axioms measured_symmetry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
