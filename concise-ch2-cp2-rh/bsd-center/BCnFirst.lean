import BCnShift
import BCnTriangle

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- At and before d there is at most one triangular contribution. -/
theorem bcn_first (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (db : IntrinsicSum Q d e b) (bc : IntrinsicSum Q b e c)
    (hn : rc_count Q e o n) (limit : Within Q e o n d)
    (read : BCnJ Q e o d b c n z) (vol : BCnC Q e o n t)
    (dc : am_mul Q e o d c u) (bu : am_mul Q e o b u l)
    (lz : am_mul Q e o l z x) (tt : IntrinsicSum Q t t y)
    (nn : am_mul Q e o n n s) (cs : am_mul Q e o c s j)
    (jj : IntrinsicSum Q j j k) (kk : IntrinsicSum Q k k h) :
    BCnGap Q e o x y h := by
  have grp := an_group w
  have hb := rc_succ hd db
  have hc := rc_succ hb bc
  have hs := count_mul w hn hn nn
  have hj := count_mul w hc hs cs
  have hk := count_add w hj hj jj
  obtain ⟨p,_,ns⟩ := cd_mul w hn hs
  obtain ⟨ht,tp⟩ := bcn_cube w hn vol nn ns
  have nc := within_trans w (within_trans w limit ⟨e,count_one w,db⟩) ⟨e,count_one w,bc⟩
  have tj := within_trans w tp (be_mono w hs nc (aq_comm w ns (cd_axis w hs))
    (aq_comm w cs (cd_axis w hs)))
  refine bcn_gap_pair w ?_ (be_plus w (be_extent w tj (be_self w ht))
    (be_extent w tj (be_self w ht)) tt jj) kk
  obtain ⟨g,hg,ng⟩ := limit
  rcases hs_row_cases w g o with go'|live
  · have dn := am_rev ((rc_add_zero w go').mp ng)
    have ze := bcn_shift_first w hd nd db bc dn read
    have hu := count_mul w hd hc dc
    have hl := count_mul w hb hu bu
    have xl := am_congr w lz (am_one_right w (cd_axis w hl)) am_refl ze
    obtain ⟨r,dd⟩ := grp.reversible.toProbeSum.total d d
    have br := bds_harmonic_add w (bo_inside w) (be_pos w hd nd) db dd
    have ds := am_move w nn (am_rev dn) (am_rev dn) am_refl
    have du := packet_commute w (aq_comm w dc (cd_axis w hc)) ds cs
    obtain ⟨v,ru,_⟩ := am_total w (cd_axis w (count_add w hd hd dd)) u
    have vk := grp.single (ad_right w grp dd du du ru) jj
    have lk := be_mono w hu br (aq_comm w bu (cd_axis w hu))
      (aq_comm w (am_move w ru am_refl am_refl vk) (cd_axis w hu))
    exact ⟨l,hl,lk,.inl xl⟩
  have zo := bcn_shift_early w hd nd db bc hn ⟨g,hg,live,ng⟩ read
  exact ⟨o,rc_null am_refl,⟨k,hk,(grp.reversible.toProbeSum.zero (ra_origin w) k).1⟩,
    .inl ((am_zero w lz).mpr (.inr zo))⟩

#print axioms bcn_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
