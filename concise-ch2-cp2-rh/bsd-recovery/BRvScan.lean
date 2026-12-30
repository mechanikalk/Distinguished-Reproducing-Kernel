import BRvSilent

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

/-- Count only spacings which can see past the zero totals.
    At every partial endpoint the used count q is at most that
    endpoint and also obeys r q ≤ n. -/
theorem brv_scan (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (blank : ∀ i y, rc_count Q e o i → Within Q e o i r → BOTotal Q e o F i y → SameRow Q y o)
    (low : ¬ BMoHigh Q e o F o n j c k b)
    (np : rpow_at Q e o n b p) (cp : am_mul Q e o c p h)
    (kg : rpow_at Q e o k k g) (gh : am_mul Q e o g h d)
    (read : BOScan Q e o (BKAt Q e o F n) o i v) (jv : am_mul Q e o j v x) :
    ∃ q t y, rc_count Q e o q ∧ Within Q e o q i ∧
      am_mul Q e o r q t ∧ Within Q e o t n ∧ am_mul Q e o q d y ∧ BMoCap Q e o k x y := by
  have hk := rc_succ hl lk
  have hh := count_mul w hc (bmo_count w hn np) cp
  have hd := count_mul w (bmo_count w hk kg) hh gh
  have aj := am_star_axis w (whole_real w hj)
  have plus := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine read (fun a s => ∀ x, am_mul Q e o j s x →
    ∃ q t y, rc_count Q e o q ∧ Within Q e o q a ∧
      am_mul Q e o r q t ∧ Within Q e o t n ∧ am_mul Q e o q d y ∧ BMoCap Q e o k x y)
    ?_ ?_ x jv
  · intro a s ao so x js
    have xo := (am_zero w js).mpr (.inr so)
    exact ⟨o,o,o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ao)⟩,
      am_zero_right w (cd_axis w hr),⟨n,hn,(zero n).1⟩,am_zero_left,
      o,o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xo⟩,
        bmo_zero w hl lk,bo_inside w⟩
  intro a m s z ha ih step add x jz
  have hm := rc_succ ha step
  have nm := roc_live w ha step
  obtain ⟨_,v',term,sv⟩ := add.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨u,js,_⟩ := am_total w aj s
  obtain ⟨q,t,y,hq,qa,rq,tn,qd,S,U,hS,uS,SU,Uy⟩ := ih u js
  obtain ⟨p',hp',rm⟩ := cd_mul w hr hm
  rcases bds_bound w (.inl hp') hn with miss|use
  · have vo := brv_silent w data hr hn blank hm nm rm miss term
    have ux := am_congr w js jz am_refl ((rc_add_zero w vo).mp sv)
    obtain ⟨a',ha',ua⟩ := uS
    exact ⟨q,t,y,hq,within_trans w qa ⟨e,count_one w,step⟩,rq,tn,qd,S,U,hS,
      ⟨a',ha',(ag_rows w ux am_refl am_refl).mp ua⟩,SU,Uy⟩
  obtain ⟨V,jV,_⟩ := am_total w aj v'
  obtain ⟨A,B,C,E,hA,VA,mB,AC,BC,cost⟩ :=
    (bmo_at w data hj hc hl lk sum (rc_null am_refl) hn hm nm
      ⟨m,hm,(zero m).1⟩ term jV np cp).resolve_left low
  obtain ⟨Q',qe⟩ := plus q e
  have hQ := rc_succ hq qe
  have le := bds_harmonic_add w qa (bo_inside w) qe step
  obtain ⟨T,_,rQ⟩ := cd_mul w hr hQ
  obtain ⟨Y,_,Qd⟩ := cd_mul w hQ hd
  obtain ⟨R,SA⟩ := plus S A
  obtain ⟨J,RJ,_⟩ := bmo_pow w (count_add w hS hA SA) hk
  exact ⟨Q',T,Y,hQ,le,rQ,within_trans w (be_mono w hr le rQ rm) use,Qd,
    R,J,count_add w hS hA SA,bds_harmonic_add w uS VA (ag_distrib w sv js jV jz) SA,
    RJ,bmo_step w hl lk ha step hq qa qe hS hA SA hh kg gh SU qd Uy mB AC BC cost RJ Qd⟩

#print axioms brv_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
