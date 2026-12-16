import PathWalk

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

namespace Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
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

variable {F : X → X → X}

/- For self-paired points no second path of partner values is needed. -/
theorem diagonal_run (r : ReturnsAt K e f o) (x a b c : Flag (Links K) e f)
    (sx : x.partner=x.point) (sa : a.partner=a.point)
    (sb : b.partner=b.point) (sc : c.partner=c.point)
    (run : Runs K x.point a.point b.point c.point) :
    Runs (Table K Flag.point) x a b c := by
  obtain ⟨V,v,path⟩ := run
  have pick (n : Nat) : (input a b c n).point = input a.point b.point c.point n ∧
      (input a b c n).partner = (input a b c n).point := by
    cases n with
    | zero => exact ⟨rfl,sa⟩
    | succ k =>
      cases k with
      | zero => exact ⟨rfl,sb⟩
      | succ k => exact ⟨rfl,sc⟩
  have cell (n : Nat) : K (V n) (input a b c (drive n)).point (V n.succ) :=
    (pick (drive n)).1.symm ▸ path n
  have self (n : Nat) : Twin (Links K) e f (V n) (V n) := by
    induction n with
    | zero =>
      rw [v]
      exact sx ▸ x.matchPoint
    | succ n ih =>
      exact twin_step r ih (input a b c (drive n)) (cell n)
        (by rw [(pick (drive n)).2]; exact cell n)
  exact ⟨fun n => ⟨V n,V n,self n⟩,ReflectionTest.pair_eq _ _ v (v.trans sx.symm),cell⟩

theorem seed_partner (d : DualTests Q e f o) {j x : Flag Q e f}
    (h : Three (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine) j)
    (enc : PointEncoded (FlagPlane Q e f) (east d.1.geometry.spine)
      (north d.1.geometry.spine) j lo.code x) : x.partner=x.point := by
  have p := d.1.geometry.spine
  have hf := (flag_tests d).1.geometry
  have real := fr_real h (c:=lo) enc
  have fixed := (conjugate_iff hf.spine hf.anchor).mp (h.real_conj real)
  exact congrArg Flag.point (adjoint_unique hf.spine (flag_adjoint p x (h.real_axis real)) fixed)

#print axioms diagonal_run
#print axioms seed_partner

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
