import NativeTriangleFeedback

/-! Main construction from incidence. The geometric test is necessary and sufficient. Changing the frame to its opposite gives exactly the coordinates of the conjugate scalar. -/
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


structure CoordinateRecovery (Q : X → X → Prop) (e f o i : X) : Prop where
  plane : PlaneRecovery Q e f o
  phase : PhaseTests Q e f o
  invariant : RadialInvariance Q
  preserves : ∀ s, PreservesKernel Q (Dual Q e s)
  reproduces : ReproducesColumn (Dual Q e true) e f o
  partners : Partners (Dual Q e true) (Dual Q e false) e f o
  quadrance : PhaseSolution (RowQuadrance Q e f o) (Dual Q e true) e f o
  spread : PhaseSolution (RowSpread Q e f o) (Dual Q e true) e f o
  coordinates : ∀ A, RowGraph Q e f o A → CoordinatePlane A Q e f o i
  compare : ∀ A B, RowGraph Q e f o A → RowGraph Q e f o B →
    ∀ x a b, TableCoordinates A i x a b ↔ TableCoordinates B i x a b
  kernel : ∀ A, RowGraph Q e f o A → ∀ s, Agree (GraphKernel A s) (Dual Q e s)
  unique : ∀ K a b, Datum K e a b → Equivalent Q (KernelEdges K) → o=b ∧ Agree K (Dual Q e true)

theorem coordinate_bootstrap (g : PlaneTests Q e f o) (r : RigidFrame Q e i) :
    CoordinateRecovery Q e f o i := by
  have s := invariant_phase.mp ⟨g,i,r⟩
  have h := g.geometry
  have k := ((rigid_frame_iff h).mp r).1
  have coord (A : X → X → X → Prop) (v : RowGraph Q e f o A) := (plane_frame_iff h v).mpr r
  obtain ⟨p,u,q,t,_,uniq⟩ := phase_bootstrap s
  exact ⟨p,s,k,invariant_kernel h k,reproduces_datum.mpr u.1,u,q,t,coord,
    fun A B a b x l m => ((coord A a).reading x l m).trans ((coord B b).reading x l m).symm,
    fun _ v sign => graph_kernel h v sign,uniq⟩

theorem coordinate_iff : PlaneTests Q e f o ∧ RigidFrame Q e i ↔ CoordinateRecovery Q e f o i := by
  refine ⟨fun g => coordinate_bootstrap g.1 g.2,fun k => ⟨k.phase.1,?_⟩⟩
  have v : RowGraph Q e f o (RowQuadrance Q e f o) := .inl fun _ _ _ => Iff.rfl
  exact (plane_frame_iff k.phase.1.geometry v).mp (k.coordinates _ v)

theorem coordinate_pair (g : PlaneTests Q e f o) (r : RigidFrame Q e i) :
    ∃ j, i≠j ∧ HalfTurn Q i j ∧ Adjoint Q e f i j ∧
      (∀ x, CoordinateRecovery Q e f o x ↔ x=i ∨ x=j) ∧
      ∀ A, RowGraph Q e f o A → ∀ x y a b, Adjoint Q e f x y →
        (TableCoordinates A i x a b ↔ TableCoordinates A j y a b) := by
  have h := g.geometry
  obtain ⟨c,phase⟩ := rigid_frame h r
  obtain ⟨j,ai,ij,s⟩ := id phase
  have other := phase_reverse h.spine ai ij s
  obtain ⟨_,_,neg,all⟩ := phase_pair h.spine h.anchor c phase
  obtain rfl := (Seed.moves h.spine.incidence h.spine.moves).cancel h.spine.origin s neg
  have fixed := ((rigid_frame_iff h).mp r).1
  refine ⟨_,phase_distinct h.spine h.anchor ai ij s,half_of_sum h.spine s,ai,?_,?_⟩
  · intro x
    exact coordinate_iff.symm.trans (Iff.trans
      ⟨fun t => ((rigid_frame_iff h).mp t.2).2,fun t => ⟨g,(rigid_frame_iff h).mpr ⟨fixed,t⟩⟩⟩ (all x))
  intro A v x y a b ax
  exact (table_coordinates h v c phase).trans (Iff.trans
    ⟨fun t => t.conjugate h.spine c ai ax,fun t =>
      t.conjugate h.spine c (ai.reverse h.spine) (ax.reverse h.spine)⟩
    (table_coordinates h v c other).symm)

#print axioms CoordinateRecovery
#print axioms coordinate_bootstrap
#print axioms coordinate_iff
#print axioms coordinate_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
