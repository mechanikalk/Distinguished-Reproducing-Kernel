import NativeTriangleDecode
import NativeTriangleStabilizer
import NativeTriangleLaw
import NativeTriangleNorm

/-! Identify the two fixed sets of the symmetry group. Each scalar corresponds to a unique ordered pair, with operations read from the same table. -/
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

variable {M N D : X → X → Prop}


structure CoordinatePlane (A : X → X → X → Prop) (Q : X → X → Prop) (e f o i : X) : Prop where
  frame : TriangleFrame A Q e o i
  reading : ∀ x a b, TableCoordinates A i x a b ↔ Cartesian Q e f i x a b
  carrier : ∀ x, FixedAt A e i x ↔ Radial Q e x
  coefficients : SoloArithmetic A Q e f o
  labels : ∀ {x y z}, A x y z → FixedAt A e e z ∧ SquareValue Q e f z
  decode : ∀ x, FixedAt A e i x → ∃ a b,
    FixedAt A e e a ∧ FixedAt A e e b ∧ TableCoordinates A i x a b ∧
      ∀ u v, TableCoordinates A i x u v → u=a ∧ v=b
  encode : ∀ a b, FixedAt A e e a → FixedAt A e e b →
    ∃ x, TableCoordinates A i x a b ∧ ∀ y, TableCoordinates A i y a b → y=x
  sum : ∀ {x y a b r s}, TableCoordinates A i x a b → TableCoordinates A i y r s →
    ∀ z, ReadPlus A x y z ↔ ∃ u v, CartesianSum Q e f a b r s u v ∧ TableCoordinates A i z u v
  product : ∀ {x y a b r s}, TableCoordinates A i x a b → TableCoordinates A i y r s →
    ∀ z, ReadTimes A x y z ↔ ∃ u v, CartesianProduct Q e f a b r s u v ∧ TableCoordinates A i z u v
  norm : ∀ {x a b}, TableCoordinates A i x a b → ∃ n z, CartesianNorm Q e f a b n ∧
    Adjoint Q e f x z ∧ Times Q e f x z n ∧ (n=o ↔ a=o ∧ b=o) ∧ (n=o ↔ x=o) ∧
    (∀ y, Inverse Q e f x y ↔ n≠o ∧
      ∃ u v, TableCoordinates A i y u v ∧ CartesianInverse Q e f a b n u v) ∧
    (¬ Origin Q x → ∃ y u v, TableCoordinates A i y u v ∧ CartesianInverse Q e f a b n u v ∧
      Inverse Q e f x y ∧ Inverse Q e f y x ∧
      ∀ w, Inverse Q e f x w ∨ Inverse Q e f w x → w=y)

theorem coordinate_plane (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (frame : TriangleFrame A Q e o i) : CoordinatePlane A Q e f o i := by
  have p := h.spine
  obtain ⟨c,ph⟩ := (frame_iff h vA).mp frame
  have eq (x a b : X) := table_coordinates (x:=x) (a:=a) (b:=b) h vA c ph
  have r := fixed_axis h vA frame
  have v := fixed_coefficient h vA c
  have m : NormsCentral Q e f := fun _ _ _ g => c g
  refine ⟨frame,eq,r,solo_arithmetic h vA c,
    fun l => ⟨fixed_labels h vA c l,label_square h vA m l⟩,?_,?_,?_,?_,?_⟩
  · intro x u
    obtain ⟨_,_,d⟩ := cartesian_exists p c ph ((r x).mp u)
    exact ⟨_,_,(v _).mpr d.realPart,(v _).mpr d.imagPart,decode_cartesian h vA c ph d⟩
  · intro a b ha hb
    obtain ⟨_,d,g⟩ := cartesian_point p frame.2.1 ((v _).mp ha) ((v _).mp hb)
    exact ⟨_,(eq _ _ _).mpr d,fun y u => g y ((eq _ _ _).mp u)⟩
  · intro x y a b u w dx dy z
    have l := ((eq _ _ _).mp dx).plus_iff (z:=z) p ((eq _ _ _).mp dy)
    exact (read_plus h vA _ _ _).trans (l.trans (exists_congr fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (eq _ _ _).symm))
  · intro x y a b u w dx dy z
    have l := ((eq _ _ _).mp dx).times_iff (z:=z) p c ph ((eq _ _ _).mp dy)
    exact (read_times h vA _ _ _).trans (l.trans (exists_congr fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (eq _ _ _).symm))
  intro x a b dx
  obtain ⟨_,_,n,z,prod,k,u,inv,only⟩ := ((eq _ _ _).mp dx).norm_laws p m ph
  refine ⟨_,_,n,z,prod,k,u,fun y => (inv y).trans (and_congr Iff.rfl (exists_congr fun _ =>
    exists_congr fun _ => and_congr (eq _ _ _).symm Iff.rfl)),?_⟩
  intro nx
  obtain ⟨_,_,_,dy,w⟩ := only nx
  exact ⟨_,_,_,(eq _ _ _).mpr dy,w⟩

theorem plane_frame_iff (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    CoordinatePlane A Q e f o i ↔ RigidFrame Q e i :=
  Iff.trans ⟨fun g => g.frame,coordinate_plane h vA⟩ (triangle_rigid h vA)

#print axioms CoordinatePlane
#print axioms coordinate_plane
#print axioms plane_frame_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
