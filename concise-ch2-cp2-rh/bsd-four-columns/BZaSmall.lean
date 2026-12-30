import BZaRows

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Set D = 2r and start at 48 D⁴ + D. The fourth power of
    D times the coefficient magnitude is at most p⁴. Two square
    comparisons give D|a| ≤ p, and D itself also fits inside p. -/
theorem bza_small (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    ∃ T, rc_count Q e o T ∧ ∀ p a b v u g k q z i c m,
      CountPrime Q e o p → Within Q e o T p → Whole Q e o a →
      am_mul Q e o a a b → am_mul Q e o b b v →
      IntrinsicSum Q e e u → IntrinsicSum Q u e g → IntrinsicSum Q u u k →
      am_mul Q e o k g q → am_mul Q e o k q z →
      am_mul Q e o p p i → am_mul Q e o p i c → am_mul Q e o z c m →
      Within Q e o v m →
      ∃ c d j, rc_count Q e o c ∧ Box Q e o a c ∧ IntrinsicSum Q c e d ∧
        am_mul Q e o r d j ∧ Within Q e o j p := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨u',two'⟩ := add e e
  obtain ⟨g',three'⟩ := add u' e
  obtain ⟨k',four'⟩ := add u' u'
  have hu := rc_succ (count_one w) two'
  have hg := rc_succ hu three'
  have hk := count_add w hu hu four'
  obtain ⟨q',hq,twelve'⟩ := cd_mul w hk hg
  obtain ⟨z',hz,forty'⟩ := cd_mul w hk hq
  obtain ⟨D,rr⟩ := add r r
  have hD := count_add w hr hr rr
  obtain ⟨E,hE,DD⟩ := cd_mul w hD hD
  obtain ⟨L,hL,EE⟩ := cd_mul w hE hE
  obtain ⟨S,hS,Lz⟩ := cd_mul w hL hz
  obtain ⟨T,SD⟩ := add S D
  refine ⟨T,count_add w hS hD SD,?_⟩
  intro p a b v u g k q z i c m hp Tp ha aa bb two three four twelve forty pp pi zc vm
  have uu' := grp.single two two'
  have gg' := grp.single ((ag_rows w uu' am_refl am_refl).mp three) three'
  have kk' := grp.single ((ag_rows w uu' uu' am_refl).mp four) four'
  have qq' := am_congr w twelve twelve' kk' gg'
  have zc' := am_move w zc (am_congr w forty forty' kk' qq') am_refl am_refl
  have Sp := within_trans w ⟨D,hD,SD⟩ Tp
  have Dp := within_trans w ⟨S,hS,an_swap w SD⟩ Tp
  obtain ⟨h,hh,sign,sq⟩ : ∃ h, rc_count Q e o h ∧
      (SameRow Q a h ∨ IntrinsicSum Q h a o) ∧ am_mul Q e o h h b := by
    rcases ha with nonneg|⟨h,hh,neg⟩
    · exact ⟨a,nonneg,.inl am_refl,aa⟩
    exact ⟨h,hh,.inr neg,bs_neg_sq w aa (an_swap w neg)⟩
  obtain ⟨x,hx,Dh⟩ := cd_mul w hD hh
  obtain ⟨y,hy,xx⟩ := cd_mul w hx hx
  obtain ⟨l,_,yy⟩ := cd_mul w hy hy
  have hi := count_mul w hp.1 hp.1 pp
  have hc := count_mul w hp.1 hi pi
  obtain ⟨n,_,ii⟩ := cd_mul w hi hi
  obtain ⟨j,_,Sc⟩ := cd_mul w hS hc
  have Eb := aq_quad w Dh Dh DD sq xx
  have lj := be_mono w hL vm (aq_quad w Eb Eb EE bb yy) (bhc_assoc w Lz zc' Sc)
  have jn := be_mono w hc Sp (aq_comm w Sc (cd_axis w hc))
    (aq_comm w (bhc_assoc w pp pi ii) (cd_axis w hc))
  have yi := byw_root_order w hy hi yy ii (within_trans w lj jn)
  have xp := byw_root_order w hx hp.1 xx pp yi
  obtain ⟨d,he⟩ := add h e
  have hd := rc_succ hh he
  obtain ⟨j,hj,rd⟩ := cd_mul w hr hd
  obtain ⟨i,_,Dd⟩ := cd_mul w hD hd
  obtain ⟨t,twice⟩ := add p p
  have xD := ag_distrib w he Dh (am_one_right w (cd_axis w hD)) Dd
  exact ⟨h,d,j,hh,⟨h,hh,bo_inside w,sign⟩,he,rd,
    be_order w hu (ri_two_live w two') hj hp.1
      ((ri_double w two').mpr (ad_right w grp rr rd rd Dd))
      ((ri_double w two').mpr twice) (bds_harmonic_add w xp Dp xD twice)⟩

#print axioms bza_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
