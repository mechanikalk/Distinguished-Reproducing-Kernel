import AxisVisit
import AxisPin
import AxisLift

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s d : X}

namespace RealAxis
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A point has a name when a single program of unit expressions
   supplies a compatible list of balls touching that point. -/
def Named (Q : X → X → Prop) (e x : X) :=
  Radial Q e x ∧ ∃ U, Printed Q e e U ∧ RealAxis.Compatible Q e U ∧ Touches Q e U x

theorem lift_name {π : Y → X} {ae : Y} (lft : Polar.Lift Q e π) (p : Spine Q e f o)
    (ea : π ae=e) (u : Y) :
    Named (Pull Q π) ae u ↔ Named Q e (π u) := by
  have ri : Radial Q e (π ae) := .inl ea.symm
  have ax {U : X → X → Prop} (pr : Printed Q e e U) :
      ∀ n x, Mark Q e n → U n x → Radial Q e x :=
    fun _ _ _ v => printed_radial p (.inl rfl) pr v
  have rad := lft.axis_iff ea u
  constructor
  · rintro ⟨ru,V,pv,good,tch⟩
    obtain ⟨U,pr,uv⟩ := descend_printed lft p ea ri pv
    rw [ea] at pr
    exact ⟨rad.mp ru,U,pr,(lift_compatible_iff lft p ea uv (ax pr)).mp good,
      (lift_touches_iff lft p ea uv (ax pr) u (rad.mp ru)).mp tch⟩
  rintro ⟨ru,U,pr,good,tch⟩
  have base : Printed Q e (π ae) U := by rw [ea]; exact pr
  have uv : ∀ n x, Pull U π n x ↔ U (π n) (π x) := fun _ _ => Iff.rfl
  exact ⟨rad.mpr ru,_,lift_printed lft p ea ri base,
    (lift_compatible_iff lft p ea uv (ax pr)).mpr good,
    (lift_touches_iff lft p ea uv (ax pr) u ru).mpr tch⟩

/- A self-adjoint scalar or its unique incident partner has a
   real name. No hypothesis of existence of all contacts is used. -/
theorem fixed_names (d : DualTests Q e f o) (h : Basis.Basic Q e f i)
    (m : Mobile Q e f i) (cov : Continuity.Cover Q e)
    (loc : ∀ z, SquareValue Q e f z → Located Q e z)
    (sep : Continuity.Separated Q e f) (x : X) :
    Adjoint Q e f x x ↔ Named Q e x ∨
      (Radial Q e x ∧ ∃ y, Q x y ∧ Named Q e y) := by
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  have ab : Abelian Q e f := dilation_order p anc d.2
  have self {z : X} (nm : Named Q e z) : Adjoint Q e f z z := by
    obtain ⟨rz,V,pv,g,t⟩ := nm
    exact (touch_pin h p anc m loc sep pv rz t).1
  constructor
  · intro ax
    rcases p.split ax.1 with ox|nx
    · exact .inl ⟨ax.1,touch_zero h m ox⟩
    obtain ⟨y,ay,xy,_⟩ := spine_real_polar p anc ax nx
    rcases cov x y ax.1 ay.1 xy with vx|vy
    · exact .inl ⟨ax.1,visit_touch h d.1.geometry ab m ax vx⟩
    exact .inr ⟨ax.1,y,xy,ay.1,visit_touch h d.1.geometry ab m ay vy⟩
  rintro (nm|⟨rx,y,xy,ny⟩)
  · exact self nm
  obtain ⟨v,av,yv,_⟩ := spine_real_polar p anc (self ny) (fun zy => zy x (p.symmetric xy))
  obtain rfl := Marks.unique d ny.1 rx av.1 (.inl (p.symmetric xy)) (.inl yv)
  exact av

#print axioms Named
#print axioms lift_name
#print axioms fixed_names
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
