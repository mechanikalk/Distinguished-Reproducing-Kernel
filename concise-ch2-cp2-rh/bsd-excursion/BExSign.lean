import BExMass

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

/-- Stop at a multiple of the positive input u that reaches a.
    Either one step already suffices, or the result is at most 2a. -/
theorem bex_tune (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (aa : IntrinsicSum Q a a d) :
    ∃ m t, rc_count Q e o m ∧ am_mul Q e o m u t ∧ Within Q e o a t ∧
      (SameRow Q m e ∨ Within Q e o t d) := by
  rcases bds_bound w (.inl hu) ha with ⟨b,hb,_,ab⟩|ua
  · exact ⟨e,u,count_one w,am_one_left,⟨b,hb,ab⟩,.inl am_refl⟩
  obtain ⟨x,_,ax⟩ := cd_mul w ha hu
  have le := be_mono w ha (be_pos w hu nu) (am_one_right w (cd_axis w ha)) ax
  refine rc_induct ha (fun n => ∀ v, am_mul Q e o n u v → Within Q e o a v →
    ∃ m t, rc_count Q e o m ∧ am_mul Q e o m u t ∧ Within Q e o a t ∧
      (SameRow Q m e ∨ Within Q e o t d)) ?_ ?_ x ax le
  · rintro i io v iv ⟨b,hb,ab⟩
    have vo := (am_zero w iv).mpr (.inl io)
    exact (na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
      ((ag_rows w am_refl am_refl vo).mp ab)).1).elim
  intro i j hi ih ij v jv av
  obtain ⟨p,hp,ip⟩ := cd_mul w hi hu
  rcases bds_bound w (.inl ha) hp with ⟨b,hb,_,pb⟩|ap
  · exact ⟨j,v,rc_succ hi ij,jv,av,.inr (bds_harmonic_add w ⟨b,hb,pb⟩ ua
      (ad_right w (an_group w) ij ip am_one_left jv) aa)⟩
  exact ih p ip ap

/-- Scale in the opposite direction. The cleared magnitude reaches
    four times the denominator. Unless a unit works already it lies
    between four and eight times the denominator. -/
theorem bex_sign (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (mass : BOScan Q e o (BCnPart Q e o G l) o r v) (nv : ¬ SameRow Q v o)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (fl : am_mul Q e o q l a) (aa : IntrinsicSum Q a a d) :
    ∃ j x y, Whole Q e o j ∧ (SameRow Q j e ∨ IntrinsicSum Q e j o ∨ Box Q e o x d) ∧
      am_mul Q e o j v x ∧ IntrinsicSum Q x a y ∧ Within Q e o y o := by
  have grp := an_group w
  have hp := rc_succ (count_one w) two
  have ha := count_mul w (count_add w hp hp four) hl fl
  have nq := aq_live w ((ri_double w two).mpr four) (ri_two_live w two) (ri_two_live w two)
  have na := aq_live w fl nq nl
  have cover {t x : X} (at' : Within Q e o a t) (xt : IntrinsicSum Q x t o) :
      ∃ y, IntrinsicSum Q x a y ∧ Within Q e o y o := by
    obtain ⟨b,hb,ab⟩ := at'
    obtain ⟨y,xa⟩ := grp.reversible.toProbeSum.total x a
    exact ⟨y,xa,b,hb,defect_assoc w xa ab xt⟩
  rcases bcn_whole w data mass with hv|⟨b,hb,bv⟩
  · obtain ⟨m,t,hm,mt,le,cap⟩ := bex_tune w hv nv ha na aa
    obtain ⟨j,mj⟩ := grp.reversible.onto m o
    have hj : Whole Q e o j := .inr ⟨m,hm,mj⟩
    obtain ⟨x,jv,_⟩ := am_total w (am_star_axis w (whole_real w hj)) v
    have tx := ad_right w grp mj mt jv am_zero_left
    obtain ⟨y,xa,low⟩ := cover le (an_swap w tx)
    refine ⟨j,x,y,hj,?_,jv,xa,low⟩
    rcases cap with me|td
    · exact .inr (.inl ((ag_rows w me am_refl am_refl).mp mj))
    exact .inr (.inr ⟨t,count_mul w hm hv mt,td,.inr tx⟩)
  have nb := fun bo => nv ((rc_add_zero w bo).mp (an_swap w bv))
  obtain ⟨j,t,hj,jt,le,cap⟩ := bex_tune w hb nb ha na aa
  obtain ⟨x,jv,_⟩ := am_total w (cd_axis w hj) v
  have tx := ag_distrib w bv jt jv (am_zero_right w (cd_axis w hj))
  obtain ⟨y,xa,low⟩ := cover le (an_swap w tx)
  refine ⟨j,x,y,.inl hj,?_,jv,xa,low⟩
  rcases cap with je|td
  · exact .inl je
  exact .inr (.inr ⟨t,count_mul w hj hb jt,td,.inr tx⟩)

#print axioms bex_tune
#print axioms bex_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
