import BCvCircleBase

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


/-- Each cell in the column c gives a root of the monic quadratic
    in the ordinate with constant c²−E. -/
theorem bcv_circle_vertical (w : rw_marked Q e o f M D P)
    (hit : BCvCircle Q e o E p c y)
    (cc : am_mul Q e o c c a) (en' : IntrinsicSum Q E n a) :
    BCvRay Q e o p e o n y := by
  obtain ⟨u,b,d,cu,yy,ub,z,ez,nz⟩ := hit
  have ab := (ag_rows w (am_congr w cu cc am_refl am_refl) am_refl am_refl).mp ub
  obtain ⟨q,bn⟩ := (an_group w).reversible.toProbeSum.total b n
  have eq := (an_group w).cancel (az_rotate w en' (an_swap w bn) ab) ez am_refl
  exact ⟨y,y,b,z,am_one_left,(rc_add_zero w am_refl).mpr am_refl,yy,
    (ag_rows w am_refl am_refl eq).mp bn,nz⟩

theorem bcv_circle_two (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (sq : am_mul Q e o p p m)
    (two : IntrinsicSum Q e e a) (hc : rc_count Q e o c) (cp : Smaller Q e o c p)
    (read : CountRead Q e o C m j l)
    (sub : ∀ i, BQSeen Q e o C m i → BQSeen Q e o (BCvRing Q e o E p) m i ∧
      ∃ u, BQCell Q e o p i c u) : Within Q e o j a := by
  obtain ⟨k,_,cc⟩ := cd_mul w hc hc
  obtain ⟨n,en'⟩ := (an_group w).reversible.onto E k
  have grid := bq_grid w hp.1 hp.2.1 sq
  have row (i : X) (seen : BQSeen Q e o C m i) :
      ∃ y, rc_count Q e o y ∧ Smaller Q e o y p ∧ BQCell Q e o p i c y ∧
        BCvRay Q e o p e o n y ∧ ∀ j z, SameRow Q y z → BQCell Q e o p j c z → SameRow Q i j := by
    obtain ⟨⟨hi,ni,im,x,y,xy,hit⟩,u,cu⟩ := sub i seen
    obtain ⟨xc,yu⟩ := bq_cell_unique w hp.1 xy cu am_refl
    obtain ⟨_,hu,_,up⟩ := bcv_limits w hp sq hi ni im cu
    obtain ⟨_,_,_,_,_,single⟩ := grid.2 c u hc hu cp up
    exact ⟨u,hu,up,cu,bcv_circle_vertical w (bcv_circle_move w hit xc yu) cc en',fun j z uz cz =>
      am_trans (am_rev (single i c u am_refl am_refl cu)) (single j c z am_refl uz cz)⟩
  refine (bq_few w two read ?_).1
  intro i j l hi hj hl ij il jl
  obtain ⟨x,hx,xp,_,first,fx⟩ := row i hi
  obtain ⟨y,hy,yp,cy,second,fy⟩ := row j hj
  obtain ⟨z,hz,zp,cz,third,_⟩ := row l hl
  have all := bcv_ray_three w hp (.inl (count_one w)) (.inl (rc_null am_refl))
    hx hy hz xp yp zp first second third (fun eq => ij (fx j y eq cy))
      (fun eq => il (fx l z eq cz)) (fun eq => jl (fy l z eq cz))
  exact bp_odd_one w hp ((bcv_null w hp (.inl (count_one w))).mp all.1)

#print axioms bcv_circle_vertical
#print axioms bcv_circle_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
