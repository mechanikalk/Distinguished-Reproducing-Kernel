import ScriptSignGraph
import ScriptSignAlgebra

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open Concise.NativeIncidenceDiagram (GaussianCode PointEncoded NormGraph)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Conjugate)
open Positive Flow


/-- The squared norm of a reached point has a stream of nonnegative
    rational values. Extracting two roots keeps that property. -/
theorem script_sign_norm (h : Basis.Basic Q e f i) (g : Flow.Continuity Q e f i)
    {U : X → X → Prop} (atx : Flow.At Q e i U x) (nx : NormGraph Q e f x a) :
    ∃ b c, Conjugate Q e f b b ∧ Times Q e f b b a ∧
      Conjugate Q e f c c ∧ Times Q e f c c b ∧
      ∃ V, Flow.At Q e i V c := by
  obtain ⟨C,_,l⟩ := ScriptLimit.code_from_at h atx
  obtain ⟨F,mod⟩ := ScriptLimit.norm_speed h l.1
  have arr := ScriptLimit.norm_arrives h g (l.later (skip F) (skip_ge F)) (resample mod) nx
  obtain ⟨b,fb,bb,B,E,p,rb⟩ :=
    script_sign_graph (A:=fun n => size (C (skip F n))) h g
      (fun n => den_pos (C (skip F n))) arr
  obtain ⟨c,fc,cc,A,D,q,rc⟩ := script_sign_graph h g p rb
  obtain ⟨V,_,hit⟩ := ScriptLimit.code_from_arrive h rc
  exact ⟨b,c,fb,bb,fc,cc,V,hit⟩

/-- A reached fixed point has a represented sign. There is no need
    to resolve whether the script ever leaves zero to get the root. -/
theorem script_sign_arrive (d : DualTests Q e f o) (h : Basis.Basic Q e f i)
    (g : Flow.Continuity Q e f i) {U : X → X → Prop} (atx : Flow.At Q e i U x)
    (fixed : Adjoint Q e f x x) : NormSign Q e f x := by
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  obtain ⟨a,aa⟩ := p.product fixed.1 fixed.1
  have nx : NormGraph Q e f x a := ⟨_,adjoint_conjugate p anc fixed,aa⟩
  obtain ⟨b,c,fb,bb,fc,cc,_⟩ := script_sign_norm h g atx nx
  exact script_sign_fourth d fixed aa bb ((conjugate_iff p anc).mp fb) cc
    ((conjugate_iff p anc).mp fc)

#print axioms script_sign_norm
#print axioms script_sign_arrive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
