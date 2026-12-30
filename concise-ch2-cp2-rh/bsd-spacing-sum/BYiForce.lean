import BYiLarge
import BDsBalance
import BDsSparse
import BDsTurn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The full spacing sum at the same endpoint controls the rest.
    Switching the factor order in the filtered pass uses equality
    of the original totals, including their signs. -/
theorem byi_rest (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (two : IntrinsicSum Q e e δ) (pm : am_mul Q e o δ m α)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (total : BOTotal Q e o F n u) (nn : am_mul Q e o n n s)
    (km : SameRow Q k m ∨ IntrinsicSum Q k m o) (kj : IntrinsicSum Q k j o)
    (ku : am_mul Q e o k u x) (large : Smaller Q e o s x)
    (read : BOTotal Q e o (BDsPass Q e o (BSpRough Q e o h (BAOnes Q e)) F) n z)
    (az : am_mul Q e o α z t) (box : Box Q e o t s) :
    ∃ v g Y, BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o n v ∧
      am_mul Q e o j v g ∧ IntrinsicSum Q g g Y ∧ Smaller Q e o s Y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have rough := bsp_rough_data w (ba_ones w) hh nh
  have hp := rc_succ (count_one w) two
  obtain ⟨v,rest⟩ := bo_exists w (bl_rest_data w data rough hn) (rc_null am_refl) hn
  obtain ⟨T,full⟩ := bo_exists w (bo_sum_data w (bds_data w data rough)) (rc_null am_refl) hn
  have eq := (bo_total_iff w (bds_data w rough data) (bds_data w data rough)).mpr
    (bds_flip w rough data) n z T hn nz read full
  have uv := bds_split w data rough (bsp_rough_one w hh nh (show BAOnes Q e e e from am_refl))
    hn nz total rest full
  obtain ⟨y,kT,_⟩ := am_total w (ad_axis w ku) T
  obtain ⟨B,py',_⟩ := am_total w (cd_axis w hp) y
  have Bs := bds_orient w hm km pm hp kT py' (am_move w az am_refl eq am_refl) box
  have hj : Whole Q e o j := by
    rcases km with eq|neg
    · exact .inr ⟨m,hm,(ag_rows w eq am_refl am_refl).mp kj⟩
    exact .inl (count_move w hm ((an_group w).cancel neg kj am_refl))
  obtain ⟨Z,jv,_⟩ := am_total w (am_star_axis w (whole_real w hj)) v
  obtain ⟨Y,pZ,_⟩ := am_total w (cd_axis w hp) Z
  have hs := count_mul w hn hn nn
  have fullRest := bl_rest_data w data rough hn
  refine ⟨v,Z,Y,rest,jv,(ri_double w two).mp pZ,?_⟩
  rcases bds_bound w (whole_mul w (.inl hp) (whole_mul w hj (bo_signed w fullRest rest) jv) pZ)
    hs with big|Ys
  · exact big
  obtain ⟨X',px,_⟩ := am_total w (cd_axis w hp) x
  obtain ⟨S,ss⟩ := plus s s
  have XS := bds_harmonic_add w Bs Ys
    (ag_distrib w (bds_reverse w kj uv ku kT jv) py' pZ px) ss
  obtain ⟨i,hi,_,si⟩ := id large
  exact (read_no_back w large (be_order w hp (ri_two_live w two) (count_add w hs hi si) hs
    px ((ri_double w two).mpr ss) XS)).elim

#print axioms byi_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
