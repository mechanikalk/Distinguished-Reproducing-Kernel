import ReturnUniformFlipBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {U V : X → X → Prop}

open NativeIncidencePlane (Numeral)
variable {n m' : Nat}

variable {J : X → X → Prop}

/-- Magnitude of the successive differences, computed by doubling. -/
def uf_flip_size (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun _ i => i+i) n

theorem uf_flip_positive (n : Nat) : 1 ≤ uf_flip_size n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem uf_flip_less (lt : n < m') : uf_flip_size n < uf_flip_size m' := by
  have step (i : Nat) : uf_flip_size i < uf_flip_size (i+1) :=
    Nat.add_le_add_left (uf_flip_positive i) (uf_flip_size i)
  induction lt with
  | refl => exact step _
  | @step j _ ih => exact Nat.lt_trans ih (step j)

/-- A directed difference x+v=y becomes y'+2v=x' after the map
    2x+x'=1. The argument works in either direction. -/
theorem uf_flip_reverse (p : Spine Q e f o)
    (xx : Plus Q e f x x t) (tx : Plus Q e f t u e)
    (yy : Plus Q e f y y l) (ly : Plus Q e f l z e)
    (xv : Plus Q e f x v y) (vv : Plus Q e f v v w) : Plus Q e f z w u := by
  have tw := p.plus_medial xx vv xv xv yy
  have op := Seed.moves p.incidence p.moves
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr ly).2.1
  obtain ⟨k,wz⟩ := op.sum_exists p.origin vv.1 rz
  have eq := op.cancel p.origin (add_chain p tw wz ly) tx
  exact eq ▸ op.commute p.origin wz

/-- Two positive numeral differences cannot point in opposite
    directions at the same pair of endpoints. -/
theorem uf_flip_not_both (p : Spine Q e f o) (anc : Anchor Q e)
    (nv : Numeral Q e f (uf_flip_size n) v) (mw : Numeral Q e f (uf_flip_size m') w)
    (xv : Plus Q e f x v y) (yw : Plus Q e f y w x) : False := by
  have op := Seed.moves p.incidence p.moves
  have rv := ((p.incidence.projective_plus p.moves _ _ _).mpr xv).2.1
  have rw := ((p.incidence.projective_plus p.moves _ _ _).mpr yw).2.1
  obtain ⟨s,vw⟩ := op.sum_exists p.origin rv rw
  have so := op.cancel p.origin (add_chain p xv vw yw) (op.plus_zero yw.1 p.origin)
  have pos := Nat.le_trans (uf_flip_positive n) (Nat.le_add_right (uf_flip_size n) (uf_flip_size m'))
  exact (index_positive p anc (History.index_sum p nv mw vw) pos).2 (so.symm ▸ p.origin)

#print axioms uf_flip_size
#print axioms uf_flip_positive
#print axioms uf_flip_less
#print axioms uf_flip_reverse
#print axioms uf_flip_not_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
