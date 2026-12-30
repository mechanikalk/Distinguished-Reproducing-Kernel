import BExFind
import BExSmall

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h i j m p q d t r a b c g k l s f' : X}
variable {G R U Y : X → X → Prop}

/-- At the same endpoint i, z is the signed multiple of the first
    slice total and y the base total. The two doublings read
    v = 4(i + z - y) before testing its k-th power. -/
def BExRise (Q : X → X → Prop) (e o : X) (R U : X → X → Prop) (r a c k b : X) : Prop :=
  ∃ i x y z v u p q, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Smaller Q e o r i ∧
    BOTotal Q e o R i x ∧ BOTotal Q e o U i y ∧ am_mul Q e o a x z ∧
    (∃ w h l, IntrinsicSum Q i z w ∧ IntrinsicSum Q y h w ∧
      IntrinsicSum Q h h l ∧ IntrinsicSum Q l l v) ∧
    rc_count Q e o v ∧ ¬ SameRow Q v o ∧
    rpow_at Q e o v k u ∧ rpow_at Q e o i b p ∧ am_mul Q e o c p q ∧ Smaller Q e o q u

/-- Restore the exact linear contribution of the unit at the endpoint
    returned by the signed search. -/
theorem bex_rise (w : rw_marked Q e o f M D P)
    (left : BOData Q e o R) (right : BOData Q e o U) (data : BOData Q e o Y)
    (ha : Whole Q e o a) (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (neg : IntrinsicSum Q q j o)
    (totals : ∀ n x y u z, BOTotal Q e o R n x → BOTotal Q e o U n y →
      BOTotal Q e o Y n u → am_mul Q e o a x z → IntrinsicSum Q z u y)
    (hit : BExHit Q e o (BSzRest Q e o (BAOnes Q e) Y) r j c k b) :
    BExRise Q e o R U r a c k b := by
  obtain ⟨i,t,v,u,P',Q',hi,ni,ri,it,jt,hv,nv,vk,ib,cp,lt⟩ := hit
  obtain ⟨x,ix⟩ := (bo_sum_data w (bo_sum_data w left)).1 i hi ni
  obtain ⟨y,iy⟩ := (bo_sum_data w (bo_sum_data w right)).1 i hi ni
  obtain ⟨z,ax,_⟩ := am_total w (am_star_axis w (whole_real w ha)) x
  refine ⟨i,x,y,z,v,u,P',Q',hi,ni,ri,ix,iy,ax,?_,hv,nv,vk,ib,cp,lt⟩
  obtain ⟨s,is'⟩ := (bo_sum_data w (bo_sum_data w data)).1 i hi ni
  have its := bsz_totals w (ba_ones w) data (bex_unit w hi) it is'
  have zs := totals i x y s z ix iy is' ax
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨m,iz⟩ := plus i z
  obtain ⟨h,th⟩ := grp.reversible.onto t o
  have yh := ro_back w (defect_assoc w (an_swap w iz) its zs) th
  have hp := rc_succ (count_one w) two
  have aq := cd_axis w (count_mul w hp hp four)
  obtain ⟨x',qt,_⟩ := am_total w aq t
  obtain ⟨y',qh,_⟩ := am_total w aq h
  have xv := ad_right w grp neg qt jt am_zero_left
  have xy := ag_distrib w th qt qh (am_zero_right w aq)
  have qv := am_move w qh am_refl am_refl (grp.cancel xy xv am_refl)
  obtain ⟨l,hh⟩ := plus h h
  exact ⟨m,h,l,iz,yh,hh,(ri_double w two).mp (bhc_assoc w four ((ri_double w two).mpr hh) qv)⟩

/-- The high slice has no entries through r. In the base slice
    every nonunit through r has an excluded prime. A single later
    passing depth therefore forces the signed power excess. -/
theorem bex_slices (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (da : G d f') (na : ¬ SameRow Q f' o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t)
    (ne : ¬ SameRow Q d e) (hr : rc_count Q e o r) (rd : Smaller Q e o r d)
    (cover : BACovers Q e o r t)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (ij : IntrinsicSum Q i j m)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) m)
    (ha : Whole Q e o a) (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (kg : rpow_at Q e o k k g) (hc : rc_count Q e o c)
    (gc : am_mul Q e o g c s) (ar : Within Q e o s r) :
    BExRise Q e o (BSlSlice Q e o d t G) (BSlSlice Q e o e t G) r a c k b := by
  have one := bk_unit w (bu_start am_refl am_refl) path
  have lo := (bsl_active w hA hB mask path hd nd da na).2.2.2.2 t ht nt dt
  have hi := (bsl_active w hA hB mask path (count_one w) (am_one_live w) one
    (am_one_live w)).2.2.2.2 t ht nt ⟨t,ht,am_one_left⟩
  obtain ⟨Y,data,unit,later,terms,totals⟩ := bsg_lower w lo.1 hi.1
    (.inr ⟨fun ⟨_,hx,dx⟩ => ne (factor_one w hd hx dx).1,am_refl⟩)
    (bsl_seed w (count_one w) one t)
    ((lo.2.2.1 j m hj ij).mpr fade) ((hi.2.2.1 j m hj ij).mpr fade) ha
  have blank : ∀ n y, rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →
      Within Q e o n r → Y n y → SameRow Q y o := by
    intro n y hn nn nonunit nr ny
    have miss : ¬ CountDvd Q e o d n := fun dn =>
      read_no_back w rd (within_trans w (divisor_within w hd nn dn) nr)
    obtain ⟨u,hu,un⟩ := count_prime_factor w hn nn nonunit
    have bad : ¬ BSpAvoid Q e o t n := fun clear =>
      clear u hu un (cover u hu.1 hu.2.1 (within_trans w (divisor_within w hu.1 nn un) nr))
    have oy := terms n o o y o hn nn (.inr ⟨miss,am_refl⟩)
      (.inl ⟨n,hn,am_one_left,.inl ⟨bad,am_refl⟩⟩) ny
      (am_zero_right w (am_star_axis w (whole_real w ha)))
    exact (rc_add_zero w am_refl).mp (an_swap w oy)
  obtain ⟨u,neg⟩ := (an_group w).reversible.onto q o
  have hp := rc_succ (count_one w) two
  have hu := whole_neg w (.inl (count_mul w hp hp four)) neg
  obtain ⟨n,v,x,z,hn,_,total,uv,sq,large⟩ := bex_small w data unit nj later two four neg
  have hit := bex_find w (bsz_rest w (ba_ones w) data) hu hc hl lk sum kg gc hr ar
    (bex_blank w data unit blank) hn total uv sq large
  exact bex_rise w lo.1 hi.1 data ha two four neg totals hit

#print axioms BExRise
#print axioms bex_rise
#print axioms bex_slices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
