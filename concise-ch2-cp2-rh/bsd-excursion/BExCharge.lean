import BSgReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j l p q s t v x y z : X} {G : X → X → Prop}

/-- At every positive index, (i+1)(i+2) ≤ (2i)(3i) = 6i².
    The factor six is attained at the unit. -/
theorem bex_pair_bound (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q) (six : IntrinsicSum Q q p a)
    (ib : IntrinsicSum Q i e b) (bc : IntrinsicSum Q b e c) (prod : am_mul Q e o b c d)
    (sq : am_mul Q e o i i s) (as' : am_mul Q e o a s x) : Within Q e o d x := by
  have hp := rc_succ (count_one w) two
  obtain ⟨u,hu,pi'⟩ := cd_mul w hp hi
  obtain ⟨v,ui⟩ := (an_group w).reversible.toProbeSum.total u i
  have hv := count_add w hu hi ui
  have bu := bds_harmonic_add w (bo_inside w) (be_pos w hi ni) ib ((ri_double w two).mp pi')
  have cv := bds_harmonic_add w bu (be_pos w hi ni) bc ui
  obtain ⟨U,_,uu⟩ := cd_mul w hu hu
  obtain ⟨I,_,mul⟩ := cd_mul w hu hi
  obtain ⟨V,_,uv⟩ := cd_mul w hu hv
  have qU := aq_quad w pi' pi' ((ri_double w two).mpr four) sq uu
  have pI := bhc_assoc w pi' sq mul
  have vx := (an_group w).single (ag_distrib w ui uu mul uv)
    (ad_right w (an_group w) six qU pI as')
  exact bmo_mul w (rc_succ hi ib) hv bu cv prod (am_move w uv am_refl am_refl vx)

/-- A signed double total at most minus the square pays the entire
    reciprocal term at that index from six copies of its cleared mass.
    Both readings use the same clearing count. -/
theorem bex_charge (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (six : IntrinsicSum Q q p a) (hy : rc_count Q e o y) (iy : am_mul Q e o i y l)
    (part : BCnPart Q e o G l i t) (data : BOData Q e o G)
    (total : BOTotal Q e o G i v) (jv : am_mul Q e o j v x)
    (sq : am_mul Q e o i i s) (xs : IntrinsicSum Q x s z) (low : Within Q e o z o)
    (jt : am_mul Q e o j t b) (ab : am_mul Q e o a b c)
    (yc : IntrinsicSum Q y c d) : Within Q e o d o := by
  obtain ⟨B,C,U,V,r,u,iB,BC,iC,BU,hr,Vr,obs,ru⟩ := part
  have hB := rc_succ hi iB
  obtain ⟨T,hT,prod⟩ := cd_mul w hB (rc_succ hB BC)
  obtain ⟨W,hW,Tr⟩ := cd_mul w hT hr
  have iW := bhc_assoc w (packet_commute w prod iC BU) Tr Vr
  have yw := be_order w hi ni hy hW iy iW (bo_inside w)
  have hp := rc_succ (count_one w) two
  have ha := count_add w (count_add w hp hp four) hp six
  have hs := count_mul w hi hi sq
  obtain ⟨A,hA,as'⟩ := cd_mul w ha hs
  obtain ⟨L,_,rA⟩ := cd_mul w hr hA
  have TA := bex_pair_bound w hi ni two four six iB BC prod sq as'
  have yL := within_trans w yw (be_mono w hr TA (aq_comm w Tr (cd_axis w hr)) rA)
  have rv := am_move w ru am_refl (bk_same w (bo_sum_data w data) obs total) am_refl
  have rx := packet_commute w jv rv jt
  obtain ⟨S,_,rs⟩ := cd_mul w hr hs
  obtain ⟨Z,rz,_⟩ := am_total w (cd_axis w hr) z
  obtain ⟨Y,aZ,_⟩ := am_total w (cd_axis w ha) Z
  have cL := ag_distrib w (ag_distrib w xs rx rs rz) ab (packet_commute w rs as' rA) aZ
  have zo := be_mono w hr low rz (am_zero_right w (cd_axis w hr))
  exact within_trans w (bds_harmonic_add w (bo_inside w) yL (an_swap w yc) cL)
    (be_mono w ha zo aZ (am_zero_right w (cd_axis w ha)))

#print axioms bex_pair_bound
#print axioms bex_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
