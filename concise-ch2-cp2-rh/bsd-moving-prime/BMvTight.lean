import BMvCost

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
variable {f₁ : X}

/-- Use the earlier readings to bound x − t at scale pk. The correction
    f₁ in the second radius costs at most f₁r since r is positive.
    At the common scale spk the remaining term t costs p squares. -/
theorem bmv_tight (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (ha : rc_count Q e o a) (ae : IntrinsicSum Q a e v)
    (sv : am_mul Q e o s v u) (dp : am_mul Q e o d p g) (save : Within Q e o u g)
    (box : Box Q e o b c) (hc : rc_count Q e o c) (hf : rc_count Q e o f₁)
    (cf : IntrinsicSum Q c f₁ a) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hm : rc_count Q e o m) (sm : Within Q e o s m)
    (step : SameRow Q r m ∨ IntrinsicSum Q m e r)
    (hk : rc_count Q e o k) (sk : am_mul Q e o s k q)
    (pk : am_mul Q e o p k j) (pj : am_mul Q e o p j l)
    (hn : rc_count Q e o n) (hx : Whole Q e o x)
    (eq : BEEq Q e o p b x y z t) (small : BEBox Q e o q e n t)
    (old : BEBox Q e o j r n y) (fr : IntrinsicSum Q f₁ r a₁)
    (prev : BEBox Q e o l a₁ n z) : BEBox Q e o k m n x := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hj := count_mul w hp hk pk
  have hs := rc_succ hd de
  obtain ⟨P₁,B₁,H₁,pz,by',xP,tB⟩ := eq
  obtain ⟨δ,tδ⟩ := grp.reversible.onto t x
  obtain ⟨Z₁,δP⟩ := plus δ P₁
  have ZB := grp.cancel (az_rotate w tδ δP xP) tB am_refl
  obtain ⟨C₁,hC,cr⟩ := cd_mul w hc hr
  obtain ⟨D₁,CD⟩ := plus C₁ a₁
  have diff := be_diff w hj hC (count_add w hf hr fr)
    (be_times w box by' cr old) (be_factor w hj pj pz prev)
    ((ag_rows w am_refl am_refl ZB).mp δP) CD
  obtain ⟨F₁,_,Fr⟩ := cd_mul w hf hr
  obtain ⟨A₁,hA,ar⟩ := cd_mul w ha hr
  obtain ⟨S₁,FS⟩ := plus F₁ r
  obtain ⟨W₁,AW⟩ := plus A₁ r
  have fF := be_mono w hf (be_pos w hr nr) (am_one_right w (cd_axis w hf)) Fr
  have aS := bds_harmonic_add w fF (bo_inside w) fr FS
  have DW := bds_harmonic_add w (bo_inside w) aS CD
    (az_rotate w (ad_right w grp cf cr Fr ar) FS AW)
  obtain ⟨R₁,hR,sW⟩ := cd_mul w hs (count_add w hA hr AW)
  obtain ⟨i,hi,sj⟩ := cd_mul w hs hj
  obtain ⟨h,pR⟩ := plus p R₁
  have first := be_extend w hp (packet_commute w sk pk sj) (am_one_right w (cd_axis w hp)) small
  have second := be_extend w hs sj sW (be_more w hn DW diff)
  have total := be_add w hi hp hR first second tδ pR
  obtain ⟨M₁,hM,pm⟩ := cd_mul w hp hm
  obtain ⟨K₁,_,sM⟩ := cd_mul w hs hM
  have bound := bmv_cost w hp np hd de ha ae sv dp save hr hm sm step ar AW sW pR pm sM
  exact be_reduce w hp np hk hm hn hx pk pm
    (be_reduce w hs (roc_live w hd de) hj hM hn hx sj sM (be_more w hn bound total))

#print axioms bmv_tight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
