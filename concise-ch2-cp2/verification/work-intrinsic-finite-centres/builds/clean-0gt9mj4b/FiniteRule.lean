import FinitePrefix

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

/- Keep the whole printed list. The cutoff restricts only the new
   occurrences of the proposed centre. -/
def Through (Q : X → X → Prop) (e : X) (U : X → X → Prop) (j z : X) :=
  Radial Q e z ∧ RealAxis.Compatible Q e (fun k x => U k x ∨ (x=z ∧ Later Q e k j))

def FiniteCentres (Q : X → X → Prop) (e : X) :=
  ∀ U, Printed Q e e U → (∀ j, Mark Q e j → ∃ z, Through Q e U j z) →
    ∃ z, ∀ j, Mark Q e j → Through Q e U j z

/- Each comparison involves just two marks. A common cutoff for the
   pair lets us use a centre that survives every cutoff. -/
theorem all_through_iff (p : Spine Q e f o) (m : Mobile Q e f i) :
    (∀ j, Mark Q e j → Through Q e U j z) ↔
      Radial Q e z ∧ RealAxis.Compatible Q e (fun k x => U k x ∨ x=z) := by
  constructor
  · intro all
    refine ⟨(all _ (.zero p.origin)).1,?_⟩
    intro k s mk ms x y a b ux uy
    have tail {r : X} (mr : Mark Q e r) : Tail Q e (Later Q e r) :=
      ⟨r,mr,fun _ _ t => t⟩
    obtain ⟨j,mj,kj,sj⟩ := take_sample m (both_tails m (tail mk) (tail ms))
    exact (all j mj).2 k s mk ms x y a b (ux.imp_right fun h => ⟨h,kj⟩)
      (uy.imp_right fun h => ⟨h,sj⟩)
  rintro ⟨rz,good⟩ j _
  refine ⟨rz,?_⟩
  intro k s mk ms x y a b ux uy
  exact good k s mk ms x y a b (ux.imp_right And.left) (uy.imp_right And.left)

theorem finite_of_stationary (p : Spine Q e f o) (m : Mobile Q e f i)
    (s : Stationary Q e) : FiniteCentres Q e := by
  intro U pr each
  obtain ⟨_,_,good⟩ := each _ (.zero p.origin)
  obtain ⟨z,rz,all⟩ := s U pr (fun j k mj mk x y a b ux uy =>
    good j k mj mk x y a b (.inl ux) (.inl uy))
  exact ⟨z,(all_through_iff p m).mpr ⟨rz,all⟩⟩

theorem units_of_finite (h : Basis.Basic Q e f i) (d : DualTests Q e f o)
    (m : Mobile Q e f i) (loc : ∀ z, SquareValue Q e f z → Located Q e z)
    (s : FiniteCentres Q e) : UnitStreams Q e := by
  intro U pr fast
  have p := d.1.geometry.spine
  have each : ∀ j, Mark Q e j → ∃ z, Through Q e U j z := by
    intro j mj
    obtain ⟨z,rz,_,_,good⟩ := prefix_centre h p m pr fast mj
    exact ⟨z,rz,good⟩
  obtain ⟨z,all⟩ := s U pr each
  obtain ⟨rz,good⟩ := (all_through_iff p m).mp all
  have tch := ((constant_iff d rz).mp good).2
  exact ⟨z,end_cofinal h m pr (touch_end h p d.1.geometry.anchor m loc pr rz tch)⟩

#print axioms Through
#print axioms FiniteCentres
#print axioms all_through_iff
#print axioms finite_of_stationary
#print axioms units_of_finite
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
