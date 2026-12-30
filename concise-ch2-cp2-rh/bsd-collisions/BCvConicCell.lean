import BCvRay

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


/-- Both coordinates of each actual hit lie below the side p. -/
theorem bcv_conic_cell (w : rw_marked Q e o f M D P)
    (grid : BQGrid Q e o p m) (seen : BQSeen Q e o (BCvHit Q e o A p) m i) :
    ∃ x y, rc_count Q e o x ∧ rc_count Q e o y ∧
      Smaller Q e o x p ∧ Smaller Q e o y p ∧ BQCell Q e o p i x y ∧
      BCvPair Q e o A p x y := by
  obtain ⟨hi,ni,im,x,y,cell,pair⟩ := seen
  obtain ⟨_,_,hx,hy,⟨r,hr,nr,xr⟩,⟨s,hs,ns,ys⟩,_,single⟩ := grid.1 i hi ni im
  obtain ⟨ux,vy⟩ := single i x y am_refl cell
  exact ⟨x,y,count_move w hx ux,count_move w hy vy,
    ⟨r,hr,nr,(ag_rows w ux am_refl am_refl).mp xr⟩,
    ⟨s,hs,ns,(ag_rows w vy am_refl am_refl).mp ys⟩,cell,pair⟩

/-- Fixed abscissa c gives the monic quadratic y(y+c) + c² + A. -/
theorem bcv_conic_vertical (w : rw_marked Q e o f M D P)
    (pair : BCvPair Q e o A p x y) (xc : SameRow Q x c)
    (cc : am_mul Q e o c c a) (ca : IntrinsicSum Q a A n) :
    BCvRay Q e o p e c n y := by
  obtain ⟨k,b,d,t,g,h,xx,xy,yy,kb,td,ga,nh⟩ := pair
  have ka := am_congr w xx cc xc xc
  have cy := am_move w xy xc am_refl am_refl
  obtain ⟨l,yc⟩ := (an_group w).reversible.toProbeSum.total y c
  obtain ⟨u,ly,_⟩ := am_total w (an_sum_axis w (ad_axis w yy) (ad_axis w cc) yc) y
  have bd := ad_right w (an_group w) (an_swap w yc) cy yy ly
  have au := (ag_rows w ka am_refl am_refl).mp (az_rotate w kb bd td)
  exact ⟨y,l,u,h,am_one_left,yc,ly,az_rotate w (an_swap w au) ca ga,nh⟩

/-- This part includes the reference hit itself. Three distinct
    ordinates at the same abscissa would kill the unit coefficient. -/
theorem bcv_conic_two (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (grid : BQGrid Q e o p m)
    (two : IntrinsicSum Q e e a) (hc : rc_count Q e o c) (cp : Smaller Q e o c p)
    (read : CountRead Q e o C m j l)
    (sub : ∀ i, BQSeen Q e o C m i → BQSeen Q e o (BCvHit Q e o A p) m i ∧
      ∃ u, BQCell Q e o p i c u) : Within Q e o j a := by
  obtain ⟨k,_,cc⟩ := cd_mul w hc hc
  obtain ⟨n,ka⟩ := (an_group w).reversible.toProbeSum.total k A
  have row (i : X) (seen : BQSeen Q e o C m i) :
      ∃ y, rc_count Q e o y ∧ Smaller Q e o y p ∧ BQCell Q e o p i c y ∧
        BCvRay Q e o p e c n y ∧ ∀ j z, SameRow Q y z → BQCell Q e o p j c z → SameRow Q i j := by
    obtain ⟨hit,u,cu⟩ := sub i seen
    obtain ⟨x,y,_,hy,_,yp,xy,pair⟩ := bcv_conic_cell w grid hit
    obtain ⟨xc,yu⟩ := bq_cell_unique w hp.1 xy cu am_refl
    have hu := count_move w hy yu
    obtain ⟨b,hb,nb,yb⟩ := yp
    have up : Smaller Q e o u p := ⟨b,hb,nb,(ag_rows w yu am_refl am_refl).mp yb⟩
    obtain ⟨_,_,_,_,_,single⟩ := grid.2 c u hc hu cp up
    obtain ⟨s,t,v,d,g,h,xx,xy',yy,st,sv,ga,nh⟩ := pair
    have actual : BCvPair Q e o A p x u :=
      ⟨s,t,v,d,g,h,xx,am_move w xy' am_refl yu am_refl,am_move w yy yu yu am_refl,st,sv,ga,nh⟩
    exact ⟨u,hu,up,cu,bcv_conic_vertical w actual xc cc ka,fun j z uz cz =>
      am_trans (am_rev (single i c u am_refl am_refl cu)) (single j c z am_refl uz cz)⟩
  refine (bq_few w two read ?_).1
  intro i j l hi hj hl ij il jl
  obtain ⟨x,hx,xp,_,first,fx⟩ := row i hi
  obtain ⟨y,hy,yp,cy,second,fy⟩ := row j hj
  obtain ⟨z,hz,zp,cz,third,_⟩ := row l hl
  have ne := bcv_ray_three w hp (.inl (count_one w)) (.inl hc) hx hy hz xp yp zp
    first second third (fun eq => ij (fx j y eq cy)) (fun eq => il (fx l z eq cz))
      (fun eq => jl (fy l z eq cz))
  exact bp_odd_one w hp ((bcv_null w hp (.inl (count_one w))).mp ne.1)

#print axioms bcv_conic_cell
#print axioms bcv_conic_vertical
#print axioms bcv_conic_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
