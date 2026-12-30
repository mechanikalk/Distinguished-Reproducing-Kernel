import BPyReturn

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
variable {U U' Y Y' V V' W : X}

/-- The changing cutoff pays the loss d because l = 2d and l ≤ j.
    For a = j+l, b = p+l, r = pb the comparison is jr + ad ≤ aq.
    The exact intervening identity is jb + l = pa. -/
theorem bmd_algebra_price (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (jp : IntrinsicSum Q j e p)
    (hd : rc_count Q e o d) (dl : IntrinsicSum Q d d l) (lj : Within Q e o l j)
    (pp : am_mul Q e o p p q) (jl : IntrinsicSum Q j l a)
    (pl : IntrinsicSum Q p l b) (pb : am_mul Q e o p b r)
    (jr : am_mul Q e o j r m) (ad : am_mul Q e o a d n)
    (aq : am_mul Q e o a q k) (mn : IntrinsicSum Q m n i) :
    Within Q e o i k := by
  have grp := an_group w
  have hp := rc_succ hj jp
  have hl := count_add w hd hd dl
  have ha := count_add w hj hl jl
  obtain ⟨u,_,pj⟩ := cd_mul w hp hj
  obtain ⟨v,_,jv⟩ := cd_mul w hj hl
  obtain ⟨x,_,px⟩ := cd_mul w hp hl
  obtain ⟨z,_,jb⟩ := cd_mul w hj (count_add w hp hl pl)
  obtain ⟨y,_,pa⟩ := cd_mul w hp ha
  have uv := ag_distrib w pl (aq_comm w pj (cd_axis w hj)) jv jb
  have vx := ad_right w grp jp jv am_one_left px
  have ux := ag_distrib w jl pj px pa
  have zl := defect_assoc w uv vx ux
  have pz := packet_commute w jb pb jr
  have py := bhc_assoc w pp pa (aq_comm w aq (cd_axis w (count_mul w hp hp pp)))
  have mx := ag_distrib w zl pz px py
  obtain ⟨s,_,js⟩ := cd_mul w hj hd
  obtain ⟨t,_,lt⟩ := cd_mul w hl hd
  obtain ⟨g,_,pg⟩ := cd_mul w hp hd
  have jp' : Within Q e o j p := ⟨e,count_one w,jp⟩
  have rd := cd_axis w hd
  have sg := be_mono w hd jp' (aq_comm w js rd) (aq_comm w pg rd)
  have tg := be_mono w hd (within_trans w lj jp') (aq_comm w lt rd) (aq_comm w pg rd)
  have nx := bds_harmonic_add w sg tg (ad_right w grp jl js lt ad) (ag_distrib w dl pg pg px)
  exact bds_harmonic_add w (bo_inside w) nx mn mx

#print axioms bmd_algebra_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
