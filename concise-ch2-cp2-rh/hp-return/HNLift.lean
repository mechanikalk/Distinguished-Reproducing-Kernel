import HNBlind

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a h k x y : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V B₀ C₀ : (X × (α → X)) × (X × (α → X))}

/-- Read the response against the second slot by moving one step to
    the first slot of the successor. Its weight may be zero. -/
theorem hn_response (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (mem : R φ ρ) (rk : Aligned Q e k) (ub : HOAction Q e o F R U B₀)
    (first : HTRead Q e o F (e,φ) B₀.1 x) (second : HTRead Q e o F (k,ρ) U.2 y) :
    am_mul Q e o k x y := by
  obtain ⟨c,read⟩ := ht_read_total (A:=(e,ρ)) (B:=U.2) w idx am_unit (ho_valid ub.1).2
  have cx := (ht_original w idx mem).2.2 _ _ ub.2.2.2 c x read first
  obtain ⟨r,kr,_⟩ := am_total w rk c
  have scaled := ht_read_scale w (am_one_right w rk) read kr
  exact am_move w kr am_refl cx (ht_read_single w idx scaled second)

/-- The original input determines the complete lifted state. Apply
    the same input test to both successors to compare the response
    slots, then reverse the pairing to test membership in the core. -/
theorem hn_lift (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) (mem : R φ ρ)
    (ev : HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)))
    (first : HNFirst Q e o F R N φ) :
    HMEigen Q e o F R (HMCore Q e o F R N) h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) := by
  have act := ho_retain w idx mem ev
  have core : HMCore Q e o F R N ((e,φ),(k,ρ)) := by
    refine (hm_determined w idx seed).mpr ⟨act.1,?_⟩
    intro U V ru rv same m n um vn
    have blind : HNBlind Q e o F R N U V := ⟨ru,rv,same⟩
    obtain ⟨B,ub⟩ := total U ru
    obtain ⟨C,vc⟩ := total V rv
    have shifted := hn_blind_step w idx total seed blind ub vc
    obtain ⟨p,left⟩ := ht_read_total (A:=(e,φ)) (B:=B.1) w idx am_unit (ho_valid ub.2.1).1
    obtain ⟨q,right⟩ := ht_read_total (A:=(e,φ)) (B:=C.1) w idx am_unit (ho_valid vc.2.1).1
    obtain ⟨_,mu⟩ := ht_pair_total w idx (ho_valid act.1) (ho_valid ru)
    obtain ⟨_,nv⟩ := ht_pair_total w idx (ho_valid act.1) (ho_valid rv)
    have su := ht_pair_star w idx mu um
    have sv := ht_pair_star w idx nv vn
    obtain ⟨a,b,ua,ub',ab⟩ := mu
    obtain ⟨c,d,vc',vd,cd⟩ := nv
    have ac := first U V blind a c ua vc'
    have pb := hn_response w idx mem ev.1.2.1 ub left ub'
    have qd := hn_response w idx mem ev.1.2.1 vc right vd
    have bd := am_congr w pb qd am_refl (first B C shifted p q left right)
    exact am_star_congr w su sv ((an_group w).single ((ag_rows w ac bd am_refl).mp ab) cd)
  exact ⟨⟨core,hm_stable w idx total seed core act,act⟩,ev.2.1,
    fun Y hy => ev.2.2 Y (ho_valid hy.1)⟩

/-- Two steps multiply the input reading by the square of the signed
    value. A test with a blank input gives the second multiplication
    without choosing an inverse for either weight. -/
theorem hn_first_signal (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (mem : R φ ρ) (ev : HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)))
    (hh : am_mul Q e o h h a)
    (ub : HOAction Q e o F R U B₀) (bc : HOAction Q e o F R B₀ C₀)
    (left : HTRead Q e o F (e,φ) U.1 x) (right : HTRead Q e o F (e,φ) C₀.1 y) :
    am_mul Q e o a x y := by
  have forth := ub.2.2.1
  have back := ev.1.2
  have compare := ht_flip w idx forth.2.1 back.1 forth.1 back.2.1 (forth.2.2 _ _ back)
  obtain ⟨s,hx,_⟩ := am_total w (ad_axis w hh) x
  obtain ⟨z,one⟩ := ht_read_total (A:=(k,ρ)) (B:=B₀.2) w idx back.1 forth.2.1
  obtain ⟨t,two⟩ := ht_read_total (A:=(e,ρ)) (B:=B₀.2) w idx am_unit forth.2.1
  have sz := compare s z (ht_read_scale w (am_one_right w (ad_axis w hh)) left hx) one
  have ty := (ht_original w idx mem).2.2 _ _ bc.2.2.2 t y two right
  have valid := ht_symmetric w idx ev.1
  have pad := ht_pad (A:=(o,φ)) w idx valid.1 am_refl (am_null w)
  have put := ht_pad (A:=(o,φ)) w idx valid.2.1 am_refl (am_null w)
  have hz := ev.2.2 ((o,φ),B₀.2) ⟨am_null w,forth.2.1⟩ z t
    (pad.2 _ z one) (put.2 _ t two)
  exact am_compose w hh (am_move w hx am_refl am_refl sz) (am_move w hz am_refl am_refl ty)

#print axioms hn_response
#print axioms hn_lift
#print axioms hn_first_signal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
