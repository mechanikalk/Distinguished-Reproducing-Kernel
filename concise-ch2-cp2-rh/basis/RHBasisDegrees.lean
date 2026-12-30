import RHBasisProductLeading
import RHBasisOrder
import RHBasisProductOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- The two sides of the polynomial identity agree at every count,
    including every degree beyond the output interval. -/
theorem basis_degrees (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (target : BandSegment Q e o c c' N F)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c)
    (exp : BasisExpansion Q e o N F (BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)) A)
    (hj : rc_count Q e o j) :
    BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b) j y ↔ BasisRead Q e o F A j y := by
  let C := BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)
  have hc := count_add w ha hb ab
  have va := basis_column (I:=I) w pin ha (fun i h => ((left.2.1 i).mp h).1)
  have vb := basis_column (I:=J) w pin hb (fun i h => ((right.2.1 i).mp h).1)
  have vec : BasisVector Q e o (fun _ => True) C :=
    basis_product_vector w pin left.1 right.1 va vb
  have match' (y : X) : C j y → BasisRead Q e o F A j y := by
    intro cy
    obtain ⟨r,l,label,path⟩ := basis_entry_total w pin hc hj
    rcases ro_cases w r with zero|live
    · have outside := (zcoeff_cut w pin hc label path).mp zero
      have yo := (vec j True.intro).2.2 y o cy (basis_product_beyond w left right ab outside)
      subst y
      refine basis_lower_zero w pin hj target.1 ?_ exp.1
      intro i hi
      obtain ⟨ci,ic⟩ := (target.2.1 i).mp hi
      exact ⟨ci,fun ji => outside (within_trans w ji ic)⟩
    exact exp.2 j ((target.2.1 j).mpr ⟨hj,(zcoeff_support w pin hc label path).mp live⟩) y cy
  refine ⟨match' y,?_⟩
  intro read
  obtain ⟨z,cz⟩ := (vec j True.intro).1
  have rz := zr_axis w ((vec j True.intro).2.1 _ cz)
  have other := match' z cz
  have yz := pin (rw_exact pin rz) (basis_read_unique w pin target.1
    (fun i hi => ((target.2.1 i).mp hi).1) exp.1 read other)
  subst y
  exact cz

#print axioms basis_degrees
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
