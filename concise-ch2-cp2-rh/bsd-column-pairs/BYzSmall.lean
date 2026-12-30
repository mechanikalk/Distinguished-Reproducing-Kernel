import BYyModel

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- If a² ≤ 12p, take q = 2r and start at q²·12 + q.
    Then (q|a|)² ≤ p² and q ≤ p. Add the two bounds and cancel two. -/
theorem byz_small (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    ∃ T, rc_count Q e o T ∧ ∀ p a b u v k l m, CountPrime Q e o p →
      Within Q e o T p → Whole Q e o a → am_mul Q e o a a b →
      IntrinsicSum Q e e u → IntrinsicSum Q u e v → IntrinsicSum Q v v k →
      am_mul Q e o k u l → am_mul Q e o l p m → Within Q e o b m →
      ∃ c d j, rc_count Q e o c ∧ Box Q e o a c ∧ IntrinsicSum Q c e d ∧
        am_mul Q e o r d j ∧ Within Q e o j p := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨u',two'⟩ := add e e
  obtain ⟨v',three'⟩ := add u' e
  obtain ⟨k',six'⟩ := add v' v'
  have hu := rc_succ (count_one w) two'
  have hv := rc_succ hu three'
  obtain ⟨l',hl,ku'⟩ := cd_mul w (count_add w hv hv six') hu
  obtain ⟨q,rr⟩ := add r r
  have hq := count_add w hr hr rr
  obtain ⟨g,hg,qq⟩ := cd_mul w hq hq
  obtain ⟨s,hs,gl⟩ := cd_mul w hg hl
  obtain ⟨T,sq⟩ := add s q
  refine ⟨T,count_add w hs hq sq,?_⟩
  intro p a b u v k l m hp Tp ha aa two three six ku lp bm
  have uu' := grp.single two two'
  have vv' := grp.single ((ag_rows w uu' am_refl am_refl).mp three) three'
  have kk' := grp.single ((ag_rows w vv' vv' am_refl).mp six) six'
  have lp' := am_move w lp (am_congr w ku ku' kk' uu') am_refl am_refl
  have sp := within_trans w ⟨q,hq,sq⟩ Tp
  have qp := within_trans w ⟨s,hs,an_swap w sq⟩ Tp
  obtain ⟨c,hc,sign,cc⟩ : ∃ c, rc_count Q e o c ∧
      (SameRow Q a c ∨ IntrinsicSum Q c a o) ∧ am_mul Q e o c c b := by
    rcases ha with h|⟨c,hc,ca⟩
    · exact ⟨a,h,.inl am_refl,aa⟩
    exact ⟨c,hc,.inr ca,bs_neg_sq w aa (an_swap w ca)⟩
  obtain ⟨x,hx,qc⟩ := cd_mul w hq hc
  obtain ⟨y,_,xx⟩ := cd_mul w hx hx
  obtain ⟨z,_,prod⟩ := cd_mul w hs hp.1
  obtain ⟨n,_,pp⟩ := cd_mul w hp.1 hp.1
  have yz := be_mono w hg bm (aq_quad w qc qc qq cc xx) (bhc_assoc w gl lp' prod)
  have zn := be_mono w hp.1 sp (aq_comm w prod (cd_axis w hp.1)) pp
  have xp := byw_root_order w hx hp.1 xx pp (within_trans w yz zn)
  obtain ⟨d,ce⟩ := add c e
  have hd := rc_succ hc ce
  obtain ⟨j,hj,rd⟩ := cd_mul w hr hd
  obtain ⟨i,_,qd⟩ := cd_mul w hq hd
  obtain ⟨t,twice⟩ := add p p
  have xq := ag_distrib w ce qc (am_one_right w (cd_axis w hq)) qd
  exact ⟨c,d,j,hc,⟨c,hc,bo_inside w,sign⟩,ce,rd,
    be_order w hu (ri_two_live w two') hj hp.1
      ((ri_double w two').mpr (ad_right w grp rr rd rd qd))
      ((ri_double w two').mpr twice) (bds_harmonic_add w xp qp xq twice)⟩

#print axioms byz_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
