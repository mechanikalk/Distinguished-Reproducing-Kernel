import BObReturn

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

/-- A zero of the factor t²+t+1 would rotate the positive residues in
    triples. The unit residue is excluded by the same factor at one. -/
theorem bcl_axis_root (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (hp : CountPrime Q e o p) (pv : ¬ CountDvd Q e o p v)
    (dp : IntrinsicSum Q d e p) (vd : ¬ CountDvd Q e o v d)
    (ht : rc_count Q e o t) (tt : am_mul Q e o t t a)
    (at' : IntrinsicSum Q a t b) (be : IntrinsicSum Q b e c)
    (pc : CountDvd Q e o p c) : False := by
  have ha := count_mul w ht ht tt
  have hb := count_add w ha ht at'
  have hc := rc_succ hb be
  have spin : BTSpin Q e o p t := by
    refine ⟨ht,?_,?_⟩
    · intro te
      have ae := residue_mul w hp.1 hp.2.1 te te tt am_one_left
      have bu := residue_add w hp.1 hp.2.1 ae te at' two
      exact pv (residue_dvd_transport w hp.1
        (residue_add_right w hp.1 hp.2.1 bu (count_one w) be three) pc)
    obtain ⟨k,hk,ta⟩ := cd_mul w ht ha
    obtain ⟨_,_,tb⟩ := cd_mul w ht hb
    obtain ⟨g,_,tc⟩ := cd_mul w ht hc
    have kb := az_rotate w (ag_distrib w at' ta tt tb) at'
      (ag_distrib w be tb (am_one_right w (cd_axis w ht)) tc)
    obtain ⟨_,ge⟩ := (an_group w).reversible.toProbeSum.total g e
    obtain ⟨s,hs,ps⟩ := cd_trans w pc ⟨t,ht,aq_comm w tc (cd_axis w hc)⟩
    obtain ⟨r,hr,pr⟩ := pc
    have ki := residue_add_multiple w hk hp.1 hp.2.1 hr pr (az_rotate w kb be ge)
    have ei := residue_add_multiple w (count_one w) hp.1 hp.2.1 hs ps (an_swap w ge)
    exact ⟨k,⟨a,tt,ta⟩,residue_trans w hp.1 ki (residue_symm ei)⟩
  obtain ⟨l,_,vl,lp⟩ := bt_length w two (an_swap w three) hp spin
  exact vd (cd_move w vl am_refl (rc_injective w lp dp am_refl))

/-- Clearing the conic by the square of the inverse of a nonzero
    coordinate gives exactly the forbidden rotation factor. -/
theorem bcl_axis_ordinate (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (hp : CountPrime Q e o p) (pv : ¬ CountDvd Q e o p v)
    (dp : IntrinsicSum Q d e p) (vd : ¬ CountDvd Q e o v d)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (yp : Smaller Q e o y p)
    (xx : am_mul Q e o x x a) (xy : am_mul Q e o x y b) (yy : am_mul Q e o y y c)
    (ab : IntrinsicSum Q a b r) (rc : IntrinsicSum Q r c s)
    (ps : CountDvd Q e o p s) : SameRow Q y o := by
  rcases hs_row_cases w y o with yo|ny
  · exact yo
  have py := fixed_small_nonmultiple w hp.1 hp.2.1 hy ny yp
  obtain ⟨t,ht,k,yt,ke⟩ := count_inverse w hy hp.1 hp.2.1 (bam_coprime w hp py)
  obtain ⟨l,hl,xt⟩ := cd_mul w hx ht
  have hk := count_mul w hy ht yt
  have hr := count_add w (count_mul w hx hx xx) (count_mul w hx hy xy) ab
  have hs := count_add w hr (count_mul w hy hy yy) rc
  obtain ⟨m,hm,tt⟩ := cd_mul w ht ht
  obtain ⟨n,hn,ll⟩ := cd_mul w hl hl
  obtain ⟨i,_,lk⟩ := cd_mul w hl hk
  obtain ⟨j,_,kk⟩ := cd_mul w hk hk
  obtain ⟨q,_,rm⟩ := cd_mul w hr hm
  obtain ⟨z,_,sm⟩ := cd_mul w hs hm
  have ni := ad_right w (an_group w) ab (aq_quad w xt xt xx tt ll)
    (aq_quad w xt yt xy tt lk) rm
  have qj := ad_right w (an_group w) rc rm (aq_quad w yt yt yy tt kk) sm
  have il := residue_mul w hp.1 hp.2.1 (residue_refl w hl hp.1 hp.2.1) ke lk
    (am_one_right w (cd_axis w hl))
  have je := residue_mul w hp.1 hp.2.1 ke ke kk am_one_left
  obtain ⟨g,nl⟩ := (an_group w).reversible.toProbeSum.total n l
  obtain ⟨h,ge⟩ := (an_group w).reversible.toProbeSum.total g e
  have qg := residue_add_right w hp.1 hp.2.1 il hn (an_swap w ni) (an_swap w nl)
  have zh := residue_add w hp.1 hp.2.1 qg je qj ge
  exact (bcl_axis_root w two three hp pv dp vd hl ll nl ge
    (residue_dvd_transport w hp.1 zh (cd_trans w ps ⟨m,hm,sm⟩))).elim

#print axioms bcl_axis_root
#print axioms bcl_axis_ordinate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
