import OPGapBand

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

/-- Over a width l at most a, the square at a and every larger
    square are separated by more than the full width. -/
theorem op_gap_spread (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (la : Within Q e o l a) (ab : Smaller Q e o a b)
    (aa : am_mul Q e o a a i) (bb : am_mul Q e o b b j)
    (il : IntrinsicSum Q i l r) : ¬ Within Q e o j r := by
  obtain ⟨t,ht,nt,at'⟩ := id ab
  obtain ⟨s,hs,se⟩ := (rc_cases ht).resolve_left nt
  have et : Within Q e o e t := ⟨s,hs,an_swap w se⟩
  obtain ⟨k,_,ak⟩ := cd_mul w ha ht
  obtain ⟨p,_,ap⟩ := cd_mul w ha hb
  have rp := (op_shift w il (ag_distrib w at' aa ak ap)).mpr (within_trans w la
    (op_within_mul w ha et (am_one_right w (cd_axis w ha)) ak))
  have nb : ¬ SameRow Q b o := fun bo => nt (ro_proper w (roc_nonnegative w ha)
    (roc_nonnegative w ht) ((ag_rows w am_refl am_refl bo).mp at')).2
  exact fun jr => read_no_back w (op_growth_three_scale w hb nb ab
    (aq_comm w ap (cd_axis w hb)) bb) (within_trans w jr rp)

/-- If the first half contains a shifted square, its root is large
    enough that the second half contains none. -/
theorem op_gap_halves (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hx : rc_count Q e o x)
    (hp : rc_count Q e o p) (pq : Smaller Q e o p q)
    (hl : rc_count Q e o l) (ll : am_mul Q e o l l t) (th : IntrinsicSum Q t h r)
    (rx : Within Q e o r x) (xl : IntrinsicSum Q x l z) :
    OPGapBand Q e o h x p ∨ OPGapBand Q e o h q z := by
  have plus := (an_group w).reversible.toProbeSum.total
  rcases op_gap_band w hh hx hp with ⟨a,i,c,ha,aa,ih,xc,cp⟩|none
  · right
    intro b j g hb bb jh qg gz
    have la := (op_bound w hl ha).resolve_right (fun al => by
      have ti := (op_shift w (an_swap w th) (an_swap w ih)).mp (within_trans w rx xc)
      obtain ⟨s,_,ls⟩ := cd_mul w hl ha
      have nl : ¬ SameRow Q l o := by
        intro lo
        obtain ⟨d,hd,nd,ad⟩ := al
        exact nd (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hd)
          ((ag_rows w am_refl am_refl lo).mp ad)).2
      obtain ⟨d,hd,_,ad⟩ := id al
      exact read_no_back w (op_growth_three_scale w hl nl al ls ll)
        (within_trans w ti (op_within_mul w ha ⟨d,hd,ad⟩ aa (aq_comm w ls (cd_axis w ha)))))
    have ab := (op_bound w hb ha).resolve_left (fun ba => by
      obtain ⟨s,_,bs⟩ := cd_mul w hb ha
      have ji := within_trans w (op_within_mul w hb ba bb bs)
        (op_within_mul w ha ba (aq_comm w bs (cd_axis w ha)) aa)
      exact read_no_back w pq (within_trans w qg (within_trans w
        ((op_shift w (an_swap w jh) (an_swap w ih)).mpr ji) cp)))
    obtain ⟨u,il⟩ := plus i l
    obtain ⟨v,cl⟩ := plus c l
    have zv := (op_shift w (an_swap w xl) (an_swap w cl)).mpr xc
    have uh := an_swap w (az_rotate w (an_swap w ih) il cl)
    exact op_gap_spread w ha hb la ab aa bb il
      ((op_shift w (an_swap w jh) (an_swap w uh)).mp (within_trans w gz zv))
  exact .inl none

#print axioms op_gap_spread
#print axioms op_gap_halves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
