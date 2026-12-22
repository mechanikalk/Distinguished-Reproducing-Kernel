import OPScanScale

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

/-- For z=g², t=z², h=t² and l=h², the two inputs x=2gth and
    y=2h are both below l. Even xg is below l because 2z<t. -/
theorem op_scan_sizes (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g)
    (ng : ¬ SameRow Q g o) (dg : Smaller Q e o d g)
    (da : am_mul Q e o d g a) (gg : am_mul Q e o g g z)
    (zz : am_mul Q e o z z t) (tt : am_mul Q e o t t h)
    (th : am_mul Q e o t h m) (hh : am_mul Q e o h h l)
    (gq : am_mul Q e o g z q) (ax : am_mul Q e o a m x)
    (xp : am_mul Q e o x g p) (dy : am_mul Q e o d h y) :
    Smaller Q e o q t ∧ Smaller Q e o p l ∧ Smaller Q e o x l ∧
      Smaller Q e o y l ∧ Within Q e o g h := by
  have hd := rc_succ (count_one w) two
  have ha := count_mul w hd hg da
  have hz := count_mul w hg hg gg
  have ht := count_mul w hz hz zz
  have hh' := count_mul w ht ht tt
  have hm := count_mul w ht hh' th
  have hl := count_mul w hh' hh' hh
  have hx := count_mul w ha hm ax
  have nz := aq_live w gg ng ng
  have nt := aq_live w zz nz nz
  have nh := aq_live w tt nt nt
  have nm := aq_live w th nt nh
  have eg := read_smaller_back w two dg
  have gz := op_growth_three_scale w hg ng eg (am_one_right w (cd_axis w hg)) gg
  have qt := op_growth_three_scale w hz nz gz (aq_comm w gq (cd_axis w hz)) zz
  have gz' := count_square_bound w hg gg
  have gh := within_trans w gz' (within_trans w (count_square_bound w hz zz)
    (count_square_bound w ht tt))
  have dz := (op_bound w hz hd).resolve_left (fun zd => read_no_back w dg (within_trans w gz' zd))
  have dh := (op_bound w hh' hd).resolve_left (fun hd' => read_no_back w dg (within_trans w gh hd'))
  have yl := op_growth_three_scale w hh' nh dh (aq_comm w dy (cd_axis w hh')) hh
  obtain ⟨r,_,ag⟩ := cd_mul w ha hg
  obtain ⟨i,_,mg⟩ := cd_mul w hm hg
  have dr := op_reassociate w da gg ag
  have rt := op_growth_three_scale w hz nz dz (aq_comm w dr (cd_axis w hz)) zz
  have rm := am_compose w ag (aq_comm w mg (cd_axis w hg)) (op_reassociate w ax mg xp)
  have tm := op_reassociate w tt th hh
  have pl := op_growth_three_scale w hm nm rt (aq_comm w rm (cd_axis w hm))
    (aq_comm w tm (cd_axis w hm))
  obtain ⟨j,hj,_,ej⟩ := eg
  have below := op_within_mul w hx ⟨j,hj,ej⟩ (am_one_right w (cd_axis w hx)) xp
  have xl := (op_bound w hl hx).resolve_left (fun lx => read_no_back w pl (within_trans w lx below))
  exact ⟨qt,pl,xl,yl,gh⟩

#print axioms op_scan_sizes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
