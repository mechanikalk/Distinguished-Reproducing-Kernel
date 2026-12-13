import NativeOrbitReturnRow

/-! Remove substitutions using the full return equation before choosing an origin or a constant row. -/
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

def OrbitEquation (K : X → X → X → Prop) (e f o : X) :=
  Agree K (SaturatedRead K e f (JointRead K e f o))

theorem OrbitEquation.motion (g : OrbitEquation K e f o) : Transport K (Variation K e f) :=
  saturated_motion g

theorem OrbitEquation.joint (g : OrbitEquation K e f o) (a : Same (Links K) e x y)
    (b : Same (Links K) f x y) : SameRow (Links K) x y :=
  fun t => (Transport.links g.motion).edge (.inr ⟨a,b⟩) (variation_self _ _ _ t)

theorem OrbitEquation.rows (g : OrbitEquation K e f o) : Transport K (SameRow (Links K)) := by
  have j {x y : X} (r : SameRow (Links K) x y) : Variation K e f x y :=
    .inr ⟨fun t _ => r t,fun t _ => r t⟩
  exact ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,
    fun a b => g.motion.2.2 (j a) (j b)⟩

theorem OrbitEquation.read (g : OrbitEquation K e f o) : Agree K (JointRead K e f o) :=
  fun x y z => (g x y z).trans (saturated_restore (L:=JointRead K e f o)
    g.motion (fun _ _ _ _ => joint_read_rows e f o) x y z)

theorem OrbitEquation.productive (g : OrbitEquation K e f o) : Populated K ↔ Productive K e f o :=
  ⟨fun ⟨_,_,_,h⟩ => ⟨_,_,_,(g.read _ _ _).mp h⟩,fun ⟨_,_,_,h⟩ => ⟨_,_,_,(g.read _ _ _).mpr h⟩⟩

theorem OrbitEquation.thin (g : OrbitEquation K e f o) (s : Productive K e f o) : Thin (Links K) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,stop,_⟩ := s
  exact stop_thin g.rows stop

theorem OrbitEquation.apart (g : OrbitEquation K e f o) (s : Productive K e f o) (ne : o ≠ e) :
    ¬ Partner K f e := by
  obtain ⟨_,m,oe⟩ := s.slides
  have lo := m.along oe
  rintro ⟨_,_,pair,fe⟩
  have hi : Same (Links K) e o e :=
    fun _ rt => total_on_line lo (total_on_axis pair fe ⟨_,rt,fun _ => Iff.rfl⟩)
  exact g.thin s (g.joint hi lo) ne

#print axioms OrbitEquation
#print axioms OrbitEquation.motion
#print axioms OrbitEquation.joint
#print axioms OrbitEquation.rows
#print axioms OrbitEquation.read
#print axioms OrbitEquation.productive
#print axioms OrbitEquation.thin
#print axioms OrbitEquation.apart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
