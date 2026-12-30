import BRmReturn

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

/-- Transport a vanishing signed difference to its cell on the grid.
    The original coordinates need only agree modulo this prime. -/
theorem bor_hit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (pt : BUError Q e o A B x y n) (null : BVNull Q e o p n)
    (cell : BVCell Q e o p x y t) : BUHit Q e o A B p t := by
  obtain ⟨a,b,atT,_,_,xa,yb⟩ := cell
  obtain ⟨_,_,div⟩ := id atT
  have ha : Whole Q e o a := .inl div.2.1
  have hb : Whole Q e o b := .inl div.1
  obtain ⟨z,hz,err⟩ := bu_error w hA hB ha hb
  obtain ⟨r,s,l,u,v,⟨j,xx,xj⟩,Ax,rs,lB,yy,vo⟩ := pt
  obtain ⟨c,d,i,g,k,⟨m,aa,am⟩,Aa,cd,iB,bb,kz⟩ := id err
  have jm := bv_mul w hp ha ha xa xa xx aa
  have rc := bv_mul w hp ha (whole_mul w ha ha aa) xa jm xj am
  have sd := bv_mul w hp hA ha (bv_equal w hp am_refl) xa Ax Aa
  have li := bv_add w hp rc sd rs cd
  have ug := bv_add w hp li (bv_equal w hp am_refl) lB iB
  have vk := bv_mul w hp hb hb yb yb yy bb
  obtain ⟨l',zl',nl'⟩ := bv_diff w hp vk ug vo kz
  have nz := bv_null_diff w hp nl' null (an_swap w zl')
  obtain ⟨s',zz,_⟩ := am_total w (am_star_axis w (whole_real w hz)) z
  exact ⟨a,b,z,s',atT,err,zz,bv_square w hp nz hz am_one_left (count_one w) zz⟩

#print axioms bor_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
