import PositiveEntry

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

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

/-- A fixed scalar has a represented sign exactly when one root
    of its square is itself a norm. This is a local test at x. -/
theorem script_sign_square_iff (d : DualTests Q e f o) (fixed : Adjoint Q e f x x)
    (aa : Times Q e f x x a) :
    NormSign Q e f x ↔ ∃ b, Adjoint Q e f b b ∧ SquareValue Q e f b ∧ Times Q e f b b a := by
  have p := d.1.geometry.spine
  have comm : Abelian Q e f := dilation_order p d.1.geometry.anchor d.2
  constructor
  · rintro (sx|⟨b,⟨z,hz,opp⟩,sb⟩)
    · exact ⟨x,fixed,sx,aa⟩
    obtain rfl := p.pin hz
    have fb := norm_square_fixed p sb
    obtain ⟨_,bb⟩ := p.product fb.1 fb.1
    have eq := (ordered_heat_square_sign p comm aa bb).mpr (.inr opp)
    exact ⟨b,fb,sb,eq.symm ▸ bb⟩
  rintro ⟨b,_,sb,bb⟩
  rcases (ordered_heat_square_sign p comm aa bb).mp rfl with eq|opp
  · exact .inl (eq.symm ▸ sb)
  exact .inr ⟨b,⟨o,p.origin,opp⟩,sb⟩

/-- A fixed fourth root of x² represents one sign of x. -/
theorem script_sign_fourth (d : DualTests Q e f o) (fixed : Adjoint Q e f x x)
    (aa : Times Q e f x x a) (bb : Times Q e f b b a) (fb : Adjoint Q e f b b)
    (cc : Times Q e f c c b) (fc : Adjoint Q e f c c) : NormSign Q e f x :=
  (script_sign_square_iff d fixed aa).mpr ⟨b,fb,⟨c,c,fc,cc⟩,bb⟩

/-- With fixed roots for norms, it remains to test only fourth roots
    of squares of fixed scalars, at the scalar under consideration. -/
theorem script_sign_fourth_iff (d : DualTests Q e f o) (roots : FixedRoots Q e f)
    (fixed : Adjoint Q e f x x) (aa : Times Q e f x x a) :
    NormSign Q e f x ↔ ∃ c b, Adjoint Q e f c c ∧ Times Q e f c c b ∧ Times Q e f b b a := by
  constructor
  · intro sign
    obtain ⟨b,_,sb,bb⟩ := (script_sign_square_iff d fixed aa).mp sign
    obtain ⟨c,fc,cc⟩ := roots b sb
    exact ⟨c,b,fc,cc,bb⟩
  rintro ⟨c,b,fc,cc,bb⟩
  exact script_sign_fourth d fixed aa bb (norm_square_fixed d.1.geometry.spine ⟨c,c,fc,cc⟩) cc fc

/-- Existence of norm-valued square roots separates into fixed roots
    and representation of one sign of every fixed scalar. -/
theorem script_sign_roots (d : DualTests Q e f o) :
    (∀ a, SquareValue Q e f a → ∃ b, SquareValue Q e f b ∧ Times Q e f b b a) ↔
      FixedRoots Q e f ∧ ∀ x, Adjoint Q e f x x → NormSign Q e f x := by
  have p := d.1.geometry.spine
  constructor
  · intro roots
    constructor
    · intro a sa
      obtain ⟨b,sb,bb⟩ := roots a sa
      exact ⟨b,norm_square_fixed p sb,bb⟩
    intro x fx
    obtain ⟨a,aa⟩ := p.product fx.1 fx.1
    obtain ⟨b,sb,bb⟩ := roots a ⟨x,x,fx,aa⟩
    exact (script_sign_square_iff d fx aa).mpr ⟨b,norm_square_fixed p sb,sb,bb⟩
  rintro ⟨roots,signs⟩ a sa
  obtain ⟨x,fx,aa⟩ := roots a sa
  obtain ⟨b,_,sb,bb⟩ := (script_sign_square_iff d fx aa).mp (signs x fx)
  exact ⟨b,sb,bb⟩

#print axioms script_sign_square_iff
#print axioms script_sign_fourth
#print axioms script_sign_fourth_iff
#print axioms script_sign_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
