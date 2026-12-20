import OPCubeScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Read the whole divisor sum for a repeated prime and a different
    prime. The two outer orders and the middle order all exist at the
    supplied endpoint. Any realizations of the outer orders suffice. -/
theorem op_cube_scan (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (ne : ¬ SameRow Q p q)
    (hg : PrimeEquation Q e o i g) (hh : PrimeEquation Q e o i h)
    (gp : NormAt Q e o g p) (hq' : NormAt Q e o h q)
    (gg : am_mul Q e o g g a) (ah : am_mul Q e o a h b)
    (pp : am_mul Q e o p p r) (rq : am_mul Q e o r q v) (read : DivisorRead Q e o v c s) :
    ∃ t, IntrinsicSum Q v e t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b p p q t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g h g b p q p t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b q p p t ∧
      ∀ x j y k,
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g g h b x j →
        CubePath Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h g g b y k →
        ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
          IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C := by
  obtain ⟨t,_,left,mid,_,_,right,_⟩ := op_row_cube w hi (am_null w) hg hg hh gp gp hq' gg ah
  obtain ⟨_,_,path⟩ := left.2.1
  obtain ⟨_,_,other⟩ := right.2.1
  have ve := (op_outer_sum w hi hp hq ne hg hh gp hq' pp rq read left right path other).1
  exact ⟨t,ve,left,mid,right,fun _ _ _ _ first last =>
    (op_outer_sum w hi hp hq ne hg hh gp hq' pp rq read left right first last).2⟩

#print axioms op_cube_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
