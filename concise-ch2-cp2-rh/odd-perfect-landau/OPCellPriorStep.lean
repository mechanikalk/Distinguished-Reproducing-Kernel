import OPCellTest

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

variable {G : X → X → Prop} {L W : X}

theorem op_cell_prior_count (w : rw_marked Q e o f M D P)
    (dist : OPGridDist Q e o m i j n) : rc_count Q e o n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,hy,_,_,xx,yy,sum⟩ := dist
  exact count_add w (count_mul w hx hx xx) (count_mul w hy hy yy) sum

/-- The first update stores the distance from the origin at every
    index. Each later update multiplies it by another count. -/
theorem op_cell_prior_cache (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (run : OPGridRun Q e o (OPGridDist Q e o m) L G W) :
    rc_count Q e o L ∧ rc_count Q e o W ∧
      ∀ j a, G j a → rc_count Q e o a ∧
        ((¬ SameRow Q L o) → ∀ n, OPGridDist Q e o m o j n → CountDvd Q e o n a) := by
  refine run (fun i H s => rc_count Q e o i ∧ rc_count Q e o s ∧
    ∀ j a, H j a → rc_count Q e o a ∧
      ((¬ SameRow Q i o) → ∀ n, OPGridDist Q e o m o j n → CountDvd Q e o n a)) ?_ ?_
  · exact fun _ io => ⟨rc_null io,count_one w,fun _ _ ae =>
      ⟨count_move w (count_one w) (am_rev ae),fun ni => (ni io).elim⟩⟩
  rintro i H s j a b t ⟨hi,hs,old⟩ ij hit aa sb
  have ha := (old i a hit).1
  refine ⟨rc_succ hi ij,count_mul w hs (count_mul w ha ha aa) sb,?_⟩
  rintro k v ⟨r,g,kr,dist,rg⟩
  obtain ⟨hr,prior⟩ := old k r kr
  have hg := op_cell_prior_count w dist
  refine ⟨count_mul w hr hg rg,?_⟩
  intro _ n start
  rcases hs_row_cases w i o with io|ni
  · have gn := op_grid_dist_unique w hm io am_refl dist start
    exact ⟨r,hr,am_move w (aq_comm w rg (cd_axis w hg)) gn am_refl am_refl⟩
  exact cd_trans w (prior ni n start) ⟨g,hg,rg⟩

/-- Include one specified distance at j together with any factor
    already available in the product before j was inserted. -/
theorem op_cell_prior_step (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (jl : Smaller Q e o j L)
    (dist : OPGridDist Q e o m o j n) (hc : rc_count Q e o c) (nc : am_mul Q e o n c y)
    (prev : ∀ i H s, SameRow Q j i → OPGridRun Q e o (OPGridDist Q e o m) i H s →
      CountDvd Q e o c s) : CountDvd Q e o y W := by
  refine (run (fun i H s => OPGridRun Q e o (OPGridDist Q e o m) i H s ∧
    (Smaller Q e o j i → CountDvd Q e o y s)) ?_ ?_).2 jl
  · intro i io
    exact ⟨fun _ start _ => start i io,fun ji => (read_no_back w ji
      ⟨j,hj,an_swap w ((rc_add_zero w io).mpr am_refl)⟩).elim⟩
  rintro i H s k a b t ⟨old,ih⟩ ik hit aa sb
  obtain ⟨hi,hs,cache⟩ := op_cell_prior_cache w hm old
  obtain ⟨ha,first⟩ := cache i a hit
  have hb := count_mul w ha ha aa
  refine ⟨op_grid_append old ik hit aa sb,?_⟩
  intro jk
  rcases op_bound w hi hj with ij|ji
  · obtain ⟨r,hr,_,jr⟩ := id jk
    have ji := count_bound_antisymm w ((odd_upper w ik ⟨r,hr,jr⟩).resolve_right fun eq =>
      read_no_back w jk ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩) ij
    have na := first (fun io => nj (am_trans ji io)) n (op_grid_dist_move w dist am_refl ji am_refl)
    exact op_pair_dvd w hc hs (cd_trans w na ⟨a,ha,aa⟩) (prev i H s ji old)
      nc (aq_comm w sb (cd_axis w hb))
  exact cd_trans w (ih ji) ⟨b,hb,sb⟩

#print axioms op_cell_prior_count
#print axioms op_cell_prior_cache
#print axioms op_cell_prior_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
