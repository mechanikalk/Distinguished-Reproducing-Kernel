import AxisBalls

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
variable {B : X → X → X} {k s : X}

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

variable {π : Y → X} {ae : Y}
variable (lft : Polar.Lift Q e π) (sp : Spine Q e f o) (ea : π ae=e)
include lft sp ea

/- The common point of the two balls need not be chosen. Propagating
   the equivalence under both negations keeps the test constructive. -/
theorem lift_overlap_iff (x y a b : Y) (rx : Radial Q e (π x)) (ry : Radial Q e (π y)) :
    (¬ ¬ ∃ v, Ball (Pull Q π) ae x v a ∧ Ball (Pull Q π) ae y v b) ↔
      ¬ ¬ ∃ v, Ball Q e (π x) v (π a) ∧ Ball Q e (π y) v (π b) :=
  not_congr (not_congr (lft.witness fun v =>
    and_congr (lift_ball_iff lft sp ea x v a rx) (lift_ball_iff lft sp ea y v b ry)))

theorem lift_compatible_iff {V : Y → Y → Prop} (uv : ∀ n x, V n x ↔ U (π n) (π x))
    (axis : ∀ n x, Mark Q e n → U n x → Radial Q e x) :
    Compatible (Pull Q π) ae V ↔ Compatible Q e U := by
  have mark := lift_mark_iff lft sp ea
  have radius := Fibres.lift_radius_iff lft sp ea
  refine lft.every fun j => lft.every fun k => ?_
  constructor
  · intro c mj mk x y a b ux uy ra rb
    obtain ⟨u,rfl⟩ := lft.onto x
    obtain ⟨v,rfl⟩ := lft.onto y
    obtain ⟨s,rfl⟩ := lft.onto a
    obtain ⟨t,rfl⟩ := lft.onto b
    exact (lift_overlap_iff lft sp ea u v s t (axis _ _ mj ux) (axis _ _ mk uy)).mp
      (c ((mark j).mpr mj) ((mark k).mpr mk) u v s t ((uv j u).mpr ux)
        ((uv k v).mpr uy) ((radius j s).mpr ra) ((radius k t).mpr rb))
  intro c hj hk x y a b vx vy ra rb
  have mj := (mark j).mp hj
  have mk := (mark k).mp hk
  have ux := (uv j x).mp vx
  have uy := (uv k y).mp vy
  exact (lift_overlap_iff lft sp ea x y a b (axis _ _ mj ux) (axis _ _ mk uy)).mpr
    (c mj mk _ _ _ _ ux uy ((radius j a).mp ra) ((radius k b).mp rb))

theorem lift_touches_iff {V : Y → Y → Prop} (uv : ∀ n x, V n x ↔ U (π n) (π x))
    (axis : ∀ n x, Mark Q e n → U n x → Radial Q e x) (z : Y) (rz : Radial Q e (π z)) :
    Touches (Pull Q π) ae V z ↔ Touches Q e U (π z) := by
  have mark := lift_mark_iff lft sp ea
  have radius := Fibres.lift_radius_iff lft sp ea
  have pos := lift_positive_iff lft sp ea
  refine lft.every fun j => ?_
  constructor
  · intro hit mj x a ux ra t pt
    obtain ⟨u,rfl⟩ := lft.onto x
    obtain ⟨b,rfl⟩ := lft.onto a
    obtain ⟨s,rfl⟩ := lft.onto t
    exact (lift_overlap_iff lft sp ea u z b s (axis _ _ mj ux) rz).mp
      (hit ((mark j).mpr mj) u b ((uv j u).mpr ux) ((radius j b).mpr ra) s ((pos s).mpr pt))
  intro hit hj x a vx ra t pt
  have mj := (mark j).mp hj
  have ux := (uv j x).mp vx
  exact (lift_overlap_iff lft sp ea x z a t (axis _ _ mj ux) rz).mpr
    (hit mj _ _ ux ((radius j a).mp ra) _ ((pos t).mp pt))

theorem lift_contact_point_iff {V : Y → Y → Prop} (uv : ∀ n x, V n x ↔ U (π n) (π x))
    (pr : Printed Q e e U) :
    (∃ z, Radial (Pull Q π) ae z ∧ Touches (Pull Q π) ae V z) ↔
      ∃ z, Radial Q e z ∧ Touches Q e U z := by
  have axis : ∀ n x, Mark Q e n → U n x → Radial Q e x :=
    fun _ _ _ v => printed_radial sp (.inl rfl) pr v
  refine lft.witness fun z => ?_
  have rad := lft.axis_iff ea z
  constructor
  · rintro ⟨r,h⟩
    exact ⟨rad.mp r,(lift_touches_iff lft sp ea uv axis z (rad.mp r)).mp h⟩
  rintro ⟨r,h⟩
  exact ⟨rad.mpr r,(lift_touches_iff lft sp ea uv axis z r).mpr h⟩

/- Lift the program in one direction and descend its whole graph in
   the other. Only fibres over the marked ray use literal equality. -/
theorem lift_contact_iff : Contact (Pull Q π) ae ↔ Contact Q e := by
  have ri : Radial Q e (π ae) := .inl ea.symm
  have axis {W : X → X → Prop} (pr : Printed Q e e W) :
      ∀ n x, Mark Q e n → W n x → Radial Q e x :=
    fun _ _ _ v => printed_radial sp (.inl rfl) pr v
  constructor
  · intro test U pr cmp
    have base : Printed Q e (π ae) U := by rw [ea]; exact pr
    have lifted := lift_printed lft sp ea ri base
    have uv : ∀ n x, Pull U π n x ↔ U (π n) (π x) := fun _ _ => Iff.rfl
    exact (lift_contact_point_iff lft sp ea uv pr).mp
      (test _ lifted ((lift_compatible_iff lft sp ea uv (axis pr)).mpr cmp))
  intro test V pr cmp
  obtain ⟨U,base,uv⟩ := descend_printed lft sp ea ri pr
  rw [ea] at base
  exact (lift_contact_point_iff lft sp ea uv base).mpr
    (test _ base ((lift_compatible_iff lft sp ea uv (axis base)).mp cmp))

#print axioms lift_overlap_iff
#print axioms lift_compatible_iff
#print axioms lift_touches_iff
#print axioms lift_contact_point_iff
#print axioms lift_contact_iff
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
