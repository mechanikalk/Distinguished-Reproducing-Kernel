import AbcSmoothTwo

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d x y n t : X}

/-- An odd square followed by a power of two must be one, by
    reduction modulo four. If the power of two precedes the square,
    the two factors x−1 and x+1 differ by two and the larger is at
    least twice the smaller. Thus x is at most three in either case. -/
theorem abc_smooth_square (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (odd : ¬ CountDvd Q e o d x) (xx : am_mul Q e o x x y)
    (support : AbcSmooth Q e o d n)
    (adj : IntrinsicSum Q y e n ∨ IntrinsicSum Q e n y)
    (three : IntrinsicSum Q d e t) :
    Within Q e o x t ∧ (IntrinsicSum Q y e n → SameRow Q x e) := by
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  have pd := abc_leg_two_prime w two
  have hd := pd.1
  have nd := pd.2.1
  rcases adj with yn|en
  · have ne : ¬ SameRow Q e n := fun eq =>
      aq_live w xx nx nx (rc_injective w yn (group.reversible.toProbeSum.zero (ra_origin w) e).1
        (am_rev eq))
    have dn := abc_smooth_twice w two support (count_one w) ⟨n,support.1,am_one_left⟩
      ne (am_one_right w (cd_axis w hd))
    rcases hs_row_cases w d n with eq|diff
    · have ye := rc_injective w yn two (am_rev eq)
      have xe := (factor_one w hx hx (am_move w xx am_refl am_refl ye)).1
      exact ⟨⟨d,hd,(ag_rows w xe am_refl am_refl).mpr (an_swap w three)⟩,fun _ => xe⟩
    obtain ⟨F,four⟩ := plus t e
    have hF := rc_succ (rc_succ hd three) four
    have nF := roc_live w (rc_succ hd three) four
    have double := az_rotate w three two four
    have dd := (ri_double w two).mpr double
    have Fn := abc_smooth_twice w two support hd dn diff dd
    rcases count_square_mod_four w two three four hx xx with yo|ye
    · have dy := cd_trans w (show CountDvd Q e o d F from ⟨d,hd,dd⟩) (residue_zero_dvd w hF yo)
      exact ((count_euclid w pd hx hx xx dy).elim odd odd).elim
    have modTwo := residue_add_right w hF nF ye (count_one w) yn two
    have Fd := residue_dvd_transport w hF modTwo Fn
    exact (read_no_back w (show Smaller Q e o d F from ⟨d,hd,nd,double⟩)
      (divisor_within w hF nd Fd)).elim
  obtain ⟨a,ha,ae⟩ := (rc_cases hx).resolve_left nx
  obtain ⟨b,xe⟩ := plus x e
  have hb := rc_succ hx xe
  have ad := az_rotate w ae two xe
  obtain ⟨u,_,au⟩ := cd_mul w ha hb
  have eu := abc_square_difference w (count_one w) hx (an_swap w ae) (an_swap w xe)
    am_one_left xx au
  have ab := am_move w au am_refl am_refl (group.cancel eu en am_refl)
  have na : ¬ SameRow Q a o := fun ao => support.2.1 ((am_zero w ab).mpr (.inl ao))
  have left : AbcSmooth Q e o d a :=
    ⟨ha,na,fun p hp pa => support.2.2 p hp (cd_trans w pa ⟨b,hb,ab⟩)⟩
  have right : AbcSmooth Q e o d b :=
    ⟨hb,roc_live w hx xe,fun p hp pb =>
      support.2.2 p hp (cd_trans w pb ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩)⟩
  obtain ⟨v,_,da⟩ := cd_mul w hd ha
  obtain ⟨g,hg,vg⟩ := abc_smooth_separate w two left right ⟨d,hd,nd,ad⟩ da
  obtain ⟨s,ag⟩ := plus a g
  have sd := group.cancel (az_rotate w ((ri_double w two).mp da) ag vg) ad am_refl
  have gap := (ag_rows w am_refl am_refl sd).mp ag
  refine ⟨⟨g,hg,an_swap w ((rc_add_step w ae (an_swap w gap)).mpr three)⟩,?_⟩
  intro yn
  exact (read_no_back w (show Smaller Q e o y n from ⟨e,count_one w,am_one_live w,yn⟩)
    ⟨e,count_one w,an_swap w en⟩).elim

#print axioms abc_smooth_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
