import BCnZero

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

/-- If two consecutive layers pass, the three-factor reciprocal sum
    of the earlier totals tends to zero, with no sign restriction. -/
theorem bcn_adjacent (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (thin : BOThin Q e o G) (next : BOThin Q e o (BODiv Q e o G)) :
    BCnZero Q e o G := by
  intro m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨f₁,three⟩ := plus d e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  have hf := rc_succ hd three
  obtain ⟨p,hp,four⟩ := cd_mul w hd hd
  obtain ⟨F₁,hF,twelve⟩ := cd_mul w hp hf
  obtain ⟨k,hk,Fm⟩ := cd_mul w hF hm
  have nk := aq_live w Fm (aq_live w twelve (aq_live w four nd nd) (roc_live w hd three)) nm
  obtain ⟨B,hB,mix⟩ := bcn_mix w data thin hk nk
  obtain ⟨C,hC,small⟩ := bcn_sum w (bo_repeat_data w data) next hk nk
  obtain ⟨A,hA,after⟩ := bb_middle_after w hB hC
  refine ⟨A,hA,?_⟩
  intro n l v V hn nz An hl _ _ mass mV
  obtain ⟨Bn,Cn,_⟩ := after n An
  obtain ⟨s,hs,nn⟩ := cd_mul w hn hn
  obtain ⟨t,ht,ns⟩ := cd_mul w hn hs
  obtain ⟨j,_,lt⟩ := cd_mul w hl ht
  obtain ⟨z,jj⟩ := plus j j
  obtain ⟨Z,zz⟩ := plus z z
  obtain ⟨a,vol⟩ := bo_exists w (bo_sum_data w (bo_sum_data w (ba_ones w))) (rc_null am_refl) hn
  obtain ⟨b,aa⟩ := plus a a
  have ha := (bcn_cube w hn vol nn ns).1
  have hb := count_add w ha ha aa
  obtain ⟨q,_,wt⟩ := cd_mul w hf hb
  have tq := bcn_volume w hn nn ns vol two three aa wt
  obtain ⟨u,read⟩ := bo_exists w
    (bo_sum_data w (bo_sum_data w (bo_repeat_data w data))) (rc_null am_refl) hn
  obtain ⟨i,hi,kl⟩ := cd_mul w hk hl
  obtain ⟨r,hr,kb⟩ := cd_mul w hk hb
  obtain ⟨x,iu,_⟩ := am_total w (cd_axis w hi) u
  obtain ⟨y,rv,_⟩ := am_total w (cd_axis w hr) v
  obtain ⟨g,yg,bound⟩ := mix n l s t j a b u v i r z x y hn Bn hl nn ns lt jj vol aa
    read mass kl kb iu rv
  obtain ⟨U,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨T,tt⟩ := plus t t
  obtain ⟨R,lT,_⟩ := am_total w (cd_axis w hl) T
  have lz := am_move w lT am_refl am_refl ((an_group w).single (ag_distrib w tt lt lt lT) jj)
  have lU := bhc_assoc w (aq_comm w kl (cd_axis w hl)) ku iu
  have xz := bq_box_mul w (be_self w hl) (small n s t T u U hn nz Cn nn ns tt read ku) lU lz
  exact bcn_normalize w two three four twelve hm Fm hl (bcn_whole w data mass)
    hb ht (aq_live w ns nz (aq_live w nn nz nz)) wt tq lt jj kb rv mV zz
    (bq_box_diff w xz bound yg zz)

#print axioms bcn_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
