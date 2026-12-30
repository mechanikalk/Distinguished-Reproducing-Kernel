import BATriangle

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Compare the magnified unspaced total with the two contributions
    to its upper bound. The surplus of the doubled square term leaves
    one full copy of the square against the remainder. -/
theorem ba_extract (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e a) (four : am_mul Q e o a a m)
    (hl : rc_count Q e o l) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (nn : am_mul Q e o n n s) (total : BOTotal Q e o (BAOnes Q e) n t)
    (mv : am_mul Q e o m v x) (xs : Within Q e o x s)
    (lt' : am_mul Q e o l t u) (lv : am_mul Q e o l v y)
    (sr : am_mul Q e o s r z) (yz : IntrinsicSum Q y z b)
    (ub : Within Q e o u b) (mr : am_mul Q e o m r c) : Within Q e o l c := by
  have ha := rc_succ (count_one w) two
  have hm := count_mul w ha ha four
  have hs := count_mul w hn hn nn
  have plus := (an_group w).reversible.toProbeSum.total
  have rm := cd_axis w hm
  obtain ⟨T,tt⟩ := plus t t
  obtain ⟨A,hA,ls⟩ := cd_mul w hl hs
  obtain ⟨B,lT,_⟩ := am_total w (cd_axis w hl) T
  obtain ⟨E,_,aA⟩ := cd_mul w ha hA
  obtain ⟨U,mu,_⟩ := am_total w rm u
  obtain ⟨V,mb,_⟩ := am_total w rm b
  obtain ⟨Y,my,_⟩ := am_total w rm y
  obtain ⟨Z,mz,_⟩ := am_total w rm z
  have AB := be_mono w hl (ba_lower w hn nn total tt) ls lT
  have au := (ri_double w two).mpr (ag_distrib w tt lt' lt' lT)
  have EU := be_mono w ha AB aA (bhc_assoc w four au mu)
  obtain ⟨i,hi,Ei⟩ := within_trans w EU (be_mono w hm ub mu mb)
  obtain ⟨j,hj,Yj⟩ := be_mono w hl xs (packet_commute w mv lv my) ls
  obtain ⟨k,Ak⟩ := plus A i
  have AV := az_rotate w ((ri_double w two).mp aA) Ak Ei
  have kj := az_difference w AV (ag_distrib w yz my mz mb) Yj
  exact be_order w hs (aq_live w nn nz nz) hl (count_mul w hm hr mr)
    (aq_comm w ls (cd_axis w hs)) (packet_commute w mr sr mz)
    (within_trans w ⟨i,hi,Ak⟩ ⟨j,hj,kj⟩)

#print axioms ba_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
