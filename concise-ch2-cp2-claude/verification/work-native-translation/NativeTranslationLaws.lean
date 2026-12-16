import NativeTranslationDecode
import NativeTranslationExample

/-! Rigidity of the returning move on rows, and its distinction from a symmetry preserving every table label. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem PivotMove.same (m : PivotMove Q e f o a M) (d : MotionCore Q e f o)
    (n : PivotMove Q e f o b N) : a=b := by
  have p := m.spine d
  have l := sum_laws p
  obtain ⟨_,u⟩ := l.reversible.total e a
  obtain ⟨_,v⟩ := l.reversible.total e b
  have r := l.comm u (m.opposite d)
  have t := l.comm (n.opposite d) v
  exact p.axis ((p.low _).mpr (n.1.stays n.2.2.1))
    (l.cancel u v (fun k => (r k).trans (t k)))

theorem PivotMove.graph (m : PivotMove Q e f o a M) (d : MotionCore Q e f o) (x y : X) :
    SaturateRows Q M x y ↔ IntrinsicSum Q a x y := by
  have p := m.spine d
  have l := sum_laws p
  constructor
  · rintro ⟨_,t,r⟩
    exact (l.read l.reversible.toProbeSum).mpr ⟨_,m.adds d t,r⟩
  intro s
  obtain ⟨_,t⟩ := m.1.total x
  exact ⟨_,t,l.single (m.adds d t) s⟩

theorem table_motion (h : TableTest K e f o) (t : Transport K D) :
    D o o ∧ (∀ x y z u v w, D x u → D y v → D z w →
      (IntrinsicSum (KernelEdges K) x y z ↔ IntrinsicSum (KernelEdges K) u v w)) ∧
    ∀ a M, PivotMove (KernelEdges K) e f o a M → ¬ Transport K M := by
  have p := h.spine
  exact ⟨p.bridge_pin t.bridge,fun _ _ _ _ _ _ dx dy dz =>
    ⟨push_sum t.bridge dx dy dz,push_sum t.bridge.flip dx dy dz⟩,
    fun _ _ m s => p.unit ((s.bridge.origin m.2.1).mpr p.origin)⟩

theorem collapse_fails : ¬ MotionTest collapsed true true false := by
  rintro ⟨_,_,_,m⟩
  exact collapsed_example.2.2.2.1 m.pivot.gap

theorem motion_column (h : MotionTest Q e f o) :
    MotionGraph Q e f o A ↔ OneColumn Q e f A :=
  (motion_channel h.marked).trans (columns_channel (motion_test.mp h)).symm

def MotionRecovery (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) :=
  ReadArithmetic Q e f o A ∧ Regenerates A ∧ TranslationRecovery Q e f o K A ∧
    ∀ P, ColumnSteps (Flow.Contact A) P → MotionTest P e f o ∧ ReadArithmetic P e f o A

theorem motion_recovery (h : TranslationState Q e f o K) (v : MotionGraph Q e f o A) :
    MotionRecovery Q e f o K A := by
  have m := motion_local.mpr h.localTest
  have r := redraw_arithmetic m v
  refine ⟨r,⟨_,_,_,r.returns,r.graph⟩,h.either _ ((motion_column m).mp v),?_⟩
  intro P steps
  have g := steps_edges steps
  have u := motion_test.mpr (start_equiv (motion_test.mp r.returns) g)
  refine ⟨u,redraw_arithmetic u ((motion_channel u.marked).mpr ?_)⟩
  exact ((motion_channel r.returns.marked).mp r.graph).imp
    (fun l x y z => (l x y z).trans (g.quadrance e true x y z))
    (fun l x y z => (l x y z).trans (g.spread e true x y z))

#print axioms PivotMove.same
#print axioms PivotMove.graph
#print axioms table_motion
#print axioms collapse_fails
#print axioms motion_column
#print axioms MotionRecovery
#print axioms motion_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
