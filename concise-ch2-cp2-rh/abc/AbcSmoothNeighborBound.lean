import AbcSmoothPrimePower
import AbcSmoothOddEqual
import AbcSmoothSplit
import AbcSmoothSquare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d p r t z : X}

/-- When a power of two neighbors a power of an odd prime p, the
    larger count is at most twice p except for the pair eight, nine.
    In the exceptional case the odd prime is three. -/
theorem abc_smooth_neighbor_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (nine : am_mul Q e o t t z) (hp : CountPrime Q e o p)
    (odd : ¬ CountDvd Q e o d p) (dp : am_mul Q e o d p r)
    (neighbors : AbcSmoothNeighbors Q e o d p c) :
    Within Q e o c r ∨ (SameRow Q p t ∧ SameRow Q c z) := by
  obtain ⟨n,y,sn,sy,side⟩ := neighbors
  have adj : IntrinsicSum Q y e n ∨ IntrinsicSum Q e n y :=
    side.elim (fun h => .inr (an_swap w h.1)) (fun h => .inl (an_swap w h.1))
  obtain ⟨a,ha,ae⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ep : Within Q e o e p := ⟨a,ha,an_swap w ae⟩
  have pr := (ri_double w two).mp dp
  have small (yp : Within Q e o y p) : Within Q e o c r := by
    rcases side with ⟨_,cy⟩|⟨ey,cn⟩
    · obtain ⟨g,hg,yg⟩ := within_trans w yp (show Within Q e o p r from ⟨p,hp.1,pr⟩)
      exact ⟨g,hg,(ag_rows w cy am_refl am_refl).mpr yg⟩
    obtain ⟨g,hg,yg⟩ := yp
    obtain ⟨s,ag⟩ := (an_group w).reversible.toProbeSum.total a g
    have ns := raq_medial w (an_swap w ae) yg ey ag pr
    exact ⟨s,count_add w ha hg ag,(ag_rows w cn am_refl am_refl).mpr ns⟩
  rcases abc_smooth_prime_power w hp sy with ye|⟨i,b,j,hi,ii,bj,pj⟩|⟨i,x,_,ni,pi',xx⟩
  · exact .inl (small ⟨a,ha,(ag_rows w ye am_refl am_refl).mpr (an_swap w ae)⟩)
  · have py := abc_smooth_odd_equal w hp two odd hi ii bj pj sn adj
    exact .inl (small ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev py)⟩)
  have pd := abc_leg_two_prime w two
  have tp : Within Q e o t p := by
    refine (abc_order w (rc_succ pd.1 three) hp.1).resolve_right ?_
    intro pt
    rcases odd_upper w two (abc_radix_previous w three pt) with pe|eq
    · exact hp.2.2.1 (count_bound_antisymm w pe ep)
    exact odd (cd_move w (cd_self w pd.1) am_refl (am_rev eq))
  have hx := abc_power_count w hp.1 pi'
  have nx := abc_power_live w hp.1 hp.2.1 pi'
  have px := abc_radix_bound w ni hp.1 hp.2.1 pi'
  have dx : ¬ CountDvd Q e o d x := fun div => odd (abc_prime_of_power w pd hp.1 pi' div)
  obtain ⟨xt,unit⟩ := abc_smooth_square w two hx nx dx xx sn adj three
  have pt := count_bound_antisymm w (within_trans w px xt) tp
  have eq := count_bound_antisymm w xt (within_trans w tp px)
  rcases side with ⟨_,cy⟩|⟨ey,_⟩
  · exact .inr ⟨pt,am_trans cy (am_congr w xx nine eq eq)⟩
  have xe := unit (an_swap w ey)
  exact (hp.2.2.1 (am_trans pt (am_trans (am_rev eq) xe))).elim

#print axioms abc_smooth_neighbor_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
