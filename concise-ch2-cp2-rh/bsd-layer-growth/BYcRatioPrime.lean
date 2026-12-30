import BYbReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l p q r t u v x y : X}

/-- The two readings x and y share the same period t and the
    same comparison a. Keep the inequality a t³ ≤ (xy)² integral. -/
def BYcRatio (Q : X → X → Prop) (e o t a x y : X) : Prop :=
  ∀ b c d u v, am_mul Q e o t t b → am_mul Q e o t b c →
    am_mul Q e o a c d → am_mul Q e o x y u → am_mul Q e o u u v → Within Q e o d v

/-- Write rd as p² + h. The missing amount in pq is i(i+1),
    so the given comparison forces p ≤ h+h. -/
theorem byc_ratio_excess (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (hd : rc_count Q e o d)
    (pe : IntrinsicSum Q p e q) (di : IntrinsicSum Q d i p) (qi : IntrinsicSum Q q i r)
    (hi : rc_count Q e o i) (ie : IntrinsicSum Q i e j)
    (ij : am_mul Q e o i j k) (kk : IntrinsicSum Q k k l) (lp : Within Q e o l p)
    (pp : am_mul Q e o p p b) (rd : am_mul Q e o r d u) :
    ∃ h s, rc_count Q e o h ∧ IntrinsicSum Q b h u ∧ IntrinsicSum Q h h s ∧ Within Q e o p s := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨m,_,qd⟩ := cd_mul w hq hd
  obtain ⟨n,_,id'⟩ := cd_mul w hi hd
  obtain ⟨x,_,iq⟩ := cd_mul w hi hq
  obtain ⟨y,_,qp⟩ := cd_mul w hq hp
  have mn := ad_right w grp qi qd id' rd
  have nk := ag_distrib w (az_rotate w di ie pe) id' ij iq
  have mx := ag_distrib w di qd (aq_comm w iq (cd_axis w hq)) qp
  have uk := defect_assoc w mn nk mx
  have bp := ad_right w grp pe pp am_one_left qp
  obtain ⟨g,hg,lg⟩ := lp
  obtain ⟨h,kg⟩ := plus k g
  have hh := count_add w (count_mul w hi (rc_succ hi ie) ij) hg kg
  have kh := az_rotate w kk kg lg
  obtain ⟨v,bh⟩ := plus b h
  have vk := defect_assoc w bh (an_swap w kh) bp
  have vu := grp.cancel (an_swap w vk) (an_swap w uk) am_refl
  obtain ⟨s,twice⟩ := plus h h
  exact ⟨h,s,hh,(ag_rows w am_refl am_refl vu).mp bh,twice,
    bds_harmonic_add w ⟨g,hg,kg⟩ (bo_inside w) kh twice⟩

/-- At a repeat there is equality. At a fresh prime the increase
    over p⁴ is h(p² + rd), which is at least p³. -/
theorem byc_ratio_prime (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q) (hd : rc_count Q e o d)
    (ok : (SameRow Q q p ∧ SameRow Q d p ∧ SameRow Q r p) ∨
      (IntrinsicSum Q p e q ∧ IntrinsicSum Q d i p ∧ IntrinsicSum Q q i r ∧
        rc_count Q e o i ∧ ∃ j k l, IntrinsicSum Q i e j ∧ am_mul Q e o i j k ∧
          IntrinsicSum Q k k l ∧ Within Q e o l p)) :
    BYcRatio Q e o p q r d := by
  intro b c a u v pp pb qc rd uu
  rcases ok with ⟨qp,dp,rp⟩|⟨pe,di,qi,hi,j,k,l,ie,ij,kk,lp⟩
  · have bb := am_compose w pp pb (am_move w qc qp am_refl am_refl)
    have bu := am_congr w pp rd (am_rev rp) (am_rev dp)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w bb uu bu bu)⟩
  obtain ⟨h,s,hh,bh,twice,ps⟩ :=
    byc_ratio_excess w hp.1 hq hd pe di qi hi ie ij kk lp pp rd
  have hb := count_mul w hp.1 hp.1 pp
  have hu := count_add w hb hh bh
  obtain ⟨z,_,bb⟩ := cd_mul w hb hb
  obtain ⟨x,bu⟩ := (an_group w).reversible.toProbeSum.total b u
  obtain ⟨y,_,hx⟩ := cd_mul w hh (count_add w hb hu bu)
  obtain ⟨m,_,hb'⟩ := cd_mul w hh hb
  obtain ⟨n,_,hu'⟩ := cd_mul w hh hu
  obtain ⟨t,_,sb⟩ := cd_mul w (count_add w hh hh twice) hb
  have ct := be_mono w hb ps (aq_comm w pb (cd_axis w hb)) (aq_comm w sb (cd_axis w hb))
  have ty := bds_harmonic_add w (bo_inside w) (be_mono w hh ⟨h,hh,bh⟩ hb' hu')
    (ad_right w (an_group w) twice hb' hb' sb) (ag_distrib w bu hb' hu' hx)
  exact bds_harmonic_add w (bo_inside w) (within_trans w ct ty)
    (ad_right w (an_group w) pe (bhc_assoc w pp pb bb) am_one_left qc)
    (bp_square_gap w bb uu bu bh hx)

#print axioms BYcRatio
#print axioms byc_ratio_excess
#print axioms byc_ratio_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
