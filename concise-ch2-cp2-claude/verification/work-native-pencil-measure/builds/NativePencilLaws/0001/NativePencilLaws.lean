import NativePencilDecode

/-! The two graphs read from the measurement obey the arithmetic laws on their own domain. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

def DrawLaws (L : X → X → X → Prop) :=
  let add := DrawRead L DrawAdd
  let mul := DrawRead L DrawMultiply
  (∀ {x y z}, add x y z → add y x z) ∧
  (∀ {x y z}, mul x y z → mul y x z) ∧
  (∀ {a b c u v x y}, add a b u → add b c v → add u c x → add a v y → x = y) ∧
  (∀ {a b c u v x y}, mul a b u → mul b c v → mul u c x → mul a v y → x = y) ∧
  (∀ {a b c x u v w}, add a b c → mul x a u → mul x b v → mul x c w → add u v w) ∧
  (∀ {a b c x u v w}, add a b c → mul a x u → mul b x v → mul c x w → add u v w) ∧
  ∃ z e, e ≠ z ∧ ∀ x, (∃ y t, add x y t) →
      add x z x ∧ mul e x x ∧ mul z x z ∧ ∃ u, add x u z

theorem draw_laws (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    DrawLaws L := by
  have m := matches_drawings d v
  have ar := (measured_iff.mpr d).arithmetic
  have p := d.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  have comm : Abelian Q e f := (dilation_abelian p d.1.geometry.anchor).mp d.2
  have add : Agree (DrawRead L DrawAdd) (Plus Q e f) :=
    fun x y z => (m.add x y z).trans (ar.plus x y z)
  have mul : Agree (DrawRead L DrawMultiply) (Times Q e f) :=
    fun x y z => (m.mul x y z).trans (ar.times x y z)
  refine ⟨?_,?_,?_,?_,?_,?_,o,e,p.arithmetic.distinct,?_⟩
  · intro x y z h
    exact (add _ _ _).mpr (ops.commute p.origin ((add _ _ _).mp h))
  · intro x y z h
    exact (mul _ _ _).mpr (comm ((mul _ _ _).mp h))
  · intro a b c u v x y ab bc uc av
    exact p.plus_assoc ((add _ _ _).mp ab) ((add _ _ _).mp bc)
      ((add _ _ _).mp uc) ((add _ _ _).mp av)
  · intro a b c u v x y ab bc uc av
    exact p.mul_assoc ((mul _ _ _).mp ab) ((mul _ _ _).mp bc)
      ((mul _ _ _).mp uc) ((mul _ _ _).mp av)
  · intro a b c x u v w ab xa xb xc
    exact (add _ _ _).mpr (p.left_dist ((add _ _ _).mp ab)
      ((mul _ _ _).mp xa) ((mul _ _ _).mp xb) ((mul _ _ _).mp xc))
  · intro a b c x u v w ab ax bx cx
    exact (add _ _ _).mpr (p.right_dist ((add _ _ _).mp ab)
      ((mul _ _ _).mp ax) ((mul _ _ _).mp bx) ((mul _ _ _).mp cx))
  rintro x ⟨y,t,h⟩
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr ((add x y t).mp h)).1
  obtain ⟨u,neg⟩ := ops.solve p.origin rx (zero_axis p.origin)
  exact ⟨(add _ _ _).mpr (ops.plus_zero rx p.origin),
    (mul _ _ _).mpr (p.unit_left rx),(mul _ _ _).mpr (p.times_zero_left rx),
    u,(add _ _ _).mpr neg⟩

#print axioms DrawLaws
#print axioms draw_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
