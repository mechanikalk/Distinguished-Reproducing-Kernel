import OPInsideDigit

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

/-- At or above the side length a prime return misses every
    ordered distance in the grid. No upper estimate on the
    complete distance product is needed. -/
theorem op_inside_miss {G : X → X → Prop} (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m l)
    (hr : rc_count Q e o r) (mr : Within Q e o m r) (rr : am_mul Q e o r r s)
    (se : IntrinsicSum Q s e p) (hp : CountPrime Q e o p)
    (run : OPGridRun Q e o (OPGridDist Q e o m) l G v) : ¬ CountDvd Q e o p v := by
  apply op_cell_avoid w hm mm run hp
  intro i j u ij jl dist
  have nu : ¬ SameRow Q u o := fun uo =>
    read_no_back w ij ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev (op_grid_dist_zero w dist uo))⟩
  obtain ⟨a,b,c,d,x,y,h,g,left,right,hx,hy,gapx,gapy,xx,yy,hg⟩ := dist
  obtain ⟨k,hk,_,ik⟩ := ij
  have il := op_limit_strict w (residue_count w hm left) (count_mul w hm hm mm) ⟨k,hk,ik⟩ jl
  obtain ⟨am,bm⟩ := op_grid_point_small w hm mm il left
  obtain ⟨cm,dm⟩ := op_grid_point_small w hm mm jl right
  have xm := op_grid_gap_small w hm left.1 right.1 am cm hx gapx
  have ym := op_grid_gap_small w hm left.2.1 right.2.1 bm dm hy gapy
  have xr := (op_bound w hr hx).resolve_left fun rx => read_no_back w xm (within_trans w mr rx)
  have yr := (op_bound w hr hy).resolve_left fun ry => read_no_back w ym (within_trans w mr ry)
  rcases hs_row_cases w y o with yo|ny
  · have go := (am_zero w yy).mpr (.inr yo)
    have nx : ¬ SameRow Q x o := fun xo =>
      nu (am_trans (am_rev ((rc_add_zero w go).mp hg)) ((am_zero w xx).mpr (.inr xo)))
    exact op_inside_digit w hr rr se hp hy hx nx yr xr yy xx (an_swap w hg)
  exact op_inside_digit w hr rr se hp hx hy ny xr yr xx yy hg

#print axioms op_inside_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
