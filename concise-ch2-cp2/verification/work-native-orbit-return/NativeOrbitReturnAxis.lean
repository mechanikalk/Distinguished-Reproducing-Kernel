import NativeOrbitReturnLift

/-! The only conversion of double negation to point equality concerns partners of the marked unit. This is a condition on the orbit, with a proved converse. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {B : X → Prop}

def OrbitSeparated (K : X → X → X → Prop) (e : X) :=
  ∀ x y, Partner K e x → Partner K e y → (¬ x≠y) → x=y

theorem PathEquation.row_pair (g : PathEquation K e f o B) (row : SameRow (Links K) x y) :
    Partner K x y := by
  have m : LineMotion (Links K) (SameRow (Links K)) := by
    refine ⟨fun _ => ⟨_,fun _ => Iff.rfl⟩,fun _ => ⟨_,fun _ => Iff.rfl⟩,?_⟩
    intro u v h k
    exact ⟨fun ⟨_,r,a⟩ => ⟨_,r,fun t => (a t).trans (h t)⟩,
      fun ⟨_,r,a⟩ => ⟨_,r,fun t => (a t).trans (h t).symm⟩⟩
  exact ⟨_,_,⟨m,m,fun h a z => ⟨g.rows.2.2 h a z,g.rows.2.2 a h z⟩⟩,row⟩

theorem OrbitEquation.radial (g : OrbitEquation K e f o) (s : Productive K e f o)
    (sep : OrbitSeparated K e) (u : Partner K e x) (v : Partner K e y) :
    Radial (Links K) x y := by
  have p : PathEquation K e f o (JointStop K e f o) := g
  obtain ⟨a,r,row⟩ := Partner.aligned (pair_then (pair_back u) v)
  have va := pair_then v (pair_back (p.row_pair row))
  exact sep a y va v (g.thin s row) ▸ r

theorem ReturnsAt.orbitSeparated (m : ReturnsAt K e f o) : OrbitSeparated K e := by
  intro x y u v close
  apply (m.1.2.2.1.2 x y u v).resolve_right
  intro no
  exact Partner.live u m.active (fun z h => close (fun eq => no ⟨z,h,eq ▸ h⟩))

theorem raw_axis_iff (g : OrbitEquation K e f o) (s : Productive K e f o)
    (live : ¬ Origin (Links K) e) :
    AxisOrbit K e o ↔ AxisCover K e o ∧ OrbitSeparated K e := by
  refine ⟨fun a => ⟨a.1,?_⟩,fun ⟨r,sep⟩ => ⟨r,fun _ _ => g.radial s sep⟩⟩
  intro x y u v close
  apply (a.2 x y u v).resolve_right
  intro no
  exact Partner.live u live (fun z h => close (fun eq => no ⟨z,h,eq ▸ h⟩))

#print axioms OrbitSeparated
#print axioms PathEquation.row_pair
#print axioms OrbitEquation.radial
#print axioms ReturnsAt.orbitSeparated
#print axioms raw_axis_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
