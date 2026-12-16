import ReturnTriangleTransfer
import ReturnTriangleData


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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

open Concise.ClaudeModel Concise.ClaudeModel.Fld Concise.FieldModel Concise.FieldModel.Ordered

/-- Every returning plane contains both kinds of ambiguous triangles.
    All three edges of either triangle can be read with both signs. -/
theorem tg_witness (h : rf_law Q e o) (b : Bool) :
    ∃ x y z, Projective.pairing Q e x y o ∧ ¬ Projective.pairing Q e x z o ∧
      (∀ i, tg_side Q e i o x o x ∧ tg_side Q e i o y o z ∧
        Projective.domain Q e i x y ∧ Projective.domain Q e i x z) ∧
      tg_side Q e b x y x z ∧ ¬ tg_side Q e (!b) x y x z := by
  obtain ⟨_,s⟩ := ev_forward (rf_forward h).1
  obtain ⟨_,m⟩ := gp_exists (cb_field_law Euclid.stable Euclid.total)
    model_start h s ge_first_generated
  obtain ⟨_,_,_,a,c,r,j⟩ := tg_data (Cplx.i Euclid.Line)
    (Cplx.i_conj Euclid.stable) (Cplx.i_sq Euclid.stable) b
  obtain ⟨x,y,z,left,right,both,hit⟩ := tg_transfer model_start s m b a c r j
  refine ⟨x,y,z,left,right,both,hit,?_⟩
  intro other
  have p := s.1.spine
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,_,xz,_⟩ := pair_value p x z
  obtain ⟨_,_,zx,_⟩ := pair_value p z x
  have rev := adjoint_unique p (pair_hermitian p left yx) (adjoint_zero p)
  have side : tg_side Q e true x y x z ∧ tg_side Q e false x y x z := by
    cases b
    · exact ⟨other,hit⟩
    exact ⟨hit,other⟩
  rcases tg_joint s (both true).1 (both true).2.1 side.1 side.2 left yx xz zx with k|k
  · exact right (k.1.symm ▸ xz)
  exact right ((k.2.symm.trans rev) ▸ xz)

#print axioms tg_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
