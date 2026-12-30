import BWnNext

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Bracket a late count by consecutive squares. Their separation u
    grows past any fixed threshold, stays within the lower square z,
    and has square at most four times the upper square i. -/
theorem bwn_square_cover (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e a) (four : am_mul Q e o a a p)
    (hb : rc_count Q e o b) (hc : rc_count Q e o c) :
    ∃ d, rc_count Q e o d ∧ ∀ n, rc_count Q e o n → Within Q e o d n →
      ∃ r s z i j u, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ Within Q e o b r ∧
        IntrinsicSum Q r e s ∧ am_mul Q e o r r z ∧ am_mul Q e o s s i ∧
        rc_count Q e o j ∧ Within Q e o j u ∧ IntrinsicSum Q z j n ∧
        rc_count Q e o u ∧ Within Q e o c u ∧ IntrinsicSum Q z u i ∧ Within Q e o u z ∧
        ∀ x y, am_mul Q e o u u x → am_mul Q e o p i y → Within Q e o x y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  have ha := rc_succ he two
  obtain ⟨v,three⟩ := plus a e
  obtain ⟨g,hg,both⟩ := bb_middle_after w hb hc
  obtain ⟨k,hk,late⟩ := bb_middle_after w hg (rc_succ ha three)
  obtain ⟨d,hd,kk⟩ := cd_mul w hk hk
  refine ⟨d,hd,?_⟩
  intro n hn dn
  obtain ⟨r,root⟩ := bwn_root w hn
  have hr := root.1
  obtain ⟨z,rr,j,hj,zj⟩ := root.2.1
  obtain ⟨gr,vr,_⟩ := late r (root.2.2 k d hk kk dn)
  obtain ⟨br,cr,_⟩ := both r gr
  have nr : ¬ SameRow Q r o := by
    obtain ⟨t,ht,vt⟩ := vr
    intro ro
    exact roc_live w ha three (ro_proper w (roc_nonnegative w (rc_succ ha three))
      (roc_nonnegative w ht) ((ag_rows w am_refl am_refl ro).mp vt)).1
  obtain ⟨s,rs⟩ := plus r e
  have hs := rc_succ hr rs
  obtain ⟨i,_,ss⟩ := cd_mul w hs hs
  obtain ⟨u,ru⟩ := plus r s
  have hu := count_add w hr hs ru
  obtain ⟨l,_,rl⟩ := cd_mul w hr hs
  have zr := ag_distrib w rs rr (am_one_right w (cd_axis w hr)) rl
  have ls := ag_distrib w rs (aq_comm w rl (cd_axis w hs)) (am_one_right w (cd_axis w hs)) ss
  have zu := az_rotate w zr ru ls
  have ju := be_skip w (an_swap w zj) (an_swap w zu) (bwn_next w hn root rs ss)
  refine ⟨r,s,z,i,j,u,hr,nr,br,rs,rr,ss,hj,ju,zj,hu,within_trans w cr ⟨s,hs,ru⟩,zu,?_,?_⟩
  · obtain ⟨t,_,rt⟩ := cd_mul w hr ha
    obtain ⟨h,_,rh⟩ := cd_mul w hr (rc_succ ha three)
    have re := am_one_right w (cd_axis w hr)
    have st := bds_harmonic_add w (bo_inside w) (be_pos w hr nr) rs (ag_distrib w two re re rt)
    have uh := bds_harmonic_add w (bo_inside w) st ru (an_swap w (ag_distrib w three rt re rh))
    exact within_trans w uh (be_mono w hr vr rh rr)
  intro x y uu pi
  obtain ⟨t,ht,at'⟩ := cd_mul w ha hs
  have ut := bds_harmonic_add w ⟨e,he,rs⟩ (bo_inside w) ru ((ri_double w two).mp at')
  exact be_both w hu ht ut uu (bop_grid w four ss at' at' pi)

#print axioms bwn_square_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
