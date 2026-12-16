import ModReturnPair

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Times)
variable {X Y : Type} {Q : X → X → Prop} {π : Y → X}
variable {e f o : X} {a b : Y}

/-- Both the norm witnesses and their product are read on the original axis. -/
theorem lift_square (p : Spine Q e f o) (l : Lift Q e π) (ea : π a = e) (fb : π b = f)
    (z : Y) : SquareValue (Pull Q π) a b z ↔ SquareValue Q e f (π z) := by
  constructor
  · rintro ⟨x,y,adj,mul⟩
    exact ⟨π x,π y,(l.adjoint p ea fb).mp adj,(l.times p ea fb).mp mul⟩
  rintro ⟨x,y,adj,mul⟩
  obtain ⟨u,rfl⟩ := l.onto x
  obtain ⟨v,rfl⟩ := l.onto y
  exact ⟨u,v,(l.adjoint p ea fb).mpr adj,(l.times p ea fb).mpr mul⟩

/-- A single lift of the proposed root handles both factors of the square. -/
theorem lift_self_square (p : Spine Q e f o) (l : Lift Q e π) (ea : π a = e) (fb : π b = f)
    (z : Y) :
    (∃ x, Adjoint (Pull Q π) a b x x ∧ Times (Pull Q π) a b x x z) ↔
    ∃ x, Adjoint Q e f x x ∧ Times Q e f x x (π z) := by
  constructor
  · rintro ⟨x,adj,mul⟩
    exact ⟨π x,(l.adjoint p ea fb).mp adj,(l.times p ea fb).mp mul⟩
  rintro ⟨x,adj,mul⟩
  obtain ⟨u,rfl⟩ := l.onto x
  exact ⟨u,(l.adjoint p ea fb).mpr adj,(l.times p ea fb).mpr mul⟩

theorem lift_roots (p : Spine Q e f o) (l : Lift Q e π) (ea : π a = e) (fb : π b = f) :
    RootCell.FixedRoots (Pull Q π) a b ↔ RootCell.FixedRoots Q e f := by
  constructor
  · intro roots w hw
    obtain ⟨z,rfl⟩ := l.onto w
    exact (lift_self_square p l ea fb z).mp (roots z ((lift_square p l ea fb z).mpr hw))
  intro roots z hz
  exact (lift_self_square p l ea fb z).mpr (roots _ ((lift_square p l ea fb z).mp hz))

/-- The flag construction introduces no new root requirement and does not
    need a simultaneous choice of representatives. -/
theorem flag_roots (d : DualTests Q e f o) :
    let g := d.1.geometry.spine
    RootCell.FixedRoots (FlagPlane Q e f) (east g) (north g) ↔ RootCell.FixedRoots Q e f := by
  intro g
  exact lift_roots g (flag_lift g) (a:=east g) (b:=north g) rfl rfl

#print axioms lift_square
#print axioms lift_self_square
#print axioms lift_roots
#print axioms flag_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
