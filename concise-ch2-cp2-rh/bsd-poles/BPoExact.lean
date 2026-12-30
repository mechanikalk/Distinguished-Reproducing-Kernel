import BPoDenominator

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Odd factors can be absorbed in the final clearing. -/
theorem bpo_ratio_grow (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (live : BULive Q e o A B x)
    (hit : BPoRatio Q e o A B n x q)
    (hh : rc_count Q e o h) (oh : ¬ BPEven Q e o n h) (qh : am_mul Q e o q h d) :
    BPoRatio Q e o A B n x d := by
  obtain ⟨z,b,a,c,t,u,v,xz,hb,eb,bx,ha,oa,hc,oc,bq,tc,uz,hv,ov⟩ := hit
  obtain ⟨_,pt⟩ := xz _ (bu_live_closed w) (fun _ bad => bad.elim) live
  obtain ⟨T,th,_⟩ := am_total w (ad_axis w tc) h
  obtain ⟨U,uh,_⟩ := am_total w (ad_axis w uz) h
  obtain ⟨V,vh,_⟩ := am_total w (am_star_axis w (whole_real w hv)) h
  have he := am_one_right w (cd_axis w hh)
  have Tc := aq_quad w tc he th (am_one_right w (am_star_axis w (whole_real w hc))) uh
  have Uz := aq_quad w uz he uh (am_one_right w (zr_axis w pt.1)) vh
  exact ⟨z,b,a,c,T,U,V,xz,hb,eb,bx,ha,oa,hc,oc,bhc_assoc w bq qh th,Tc,Uz,
    whole_mul w hv (.inl hh) vh,bp_odd_product w prime hv (.inl hh) ov oh vh⟩

/-- Split off the entire column at n, including the unit when n
    misses d. The remaining count carries no further factor of n. -/
theorem bpo_split (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ k q h, rpow_at Q e o n k q ∧ rc_count Q e o h ∧
      ¬ BPEven Q e o n h ∧ am_mul Q e o q h d := by
  rcases cd_decide w prime.1 hd with yes|no
  · obtain ⟨k,q,h,_,_,pow,hh,miss,qh⟩ := bx_block_exists w hd nd prime yes
    exact ⟨k,q,h,pow,hh,fun ev => miss (bp_even_count w prime hh ev),qh⟩
  exact ⟨o,e,d,rpow_zero (cd_axis w prime.1),hd,
    fun ev => no (bp_even_count w prime hd ev),am_one_left⟩

/-- The full set of positive count ratios in the span of any pole
    is the same. They are exactly a power of four times an odd count. -/
theorem bpo_exact (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (nn : am_mul Q e o n n j) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BPoFamily Q e o A B n n x) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    BPoRatio Q e o A B n x d ↔
      ∃ k q h, rpow_at Q e o j k q ∧ rc_count Q e o h ∧
        ¬ BPEven Q e o n h ∧ am_mul Q e o q h d := by
  constructor
  · intro hit
    obtain ⟨l,q,h,pow,hh,oh,qh⟩ := bpo_split w prime hd nd
    obtain ⟨m,p,hm,om,dm,sq⟩ := bpo_ratio_square w prime hA hB pt.1 hd hit
    obtain ⟨r,hr,_⟩ := am_total w (cd_axis w hh) m
    obtain ⟨k,jk⟩ := bpo_even_power w prime nn pow (whole_mul w (.inl hh) hm hr)
      (bp_odd_product w prime (.inl hh) hm oh om hr) (bhc_assoc w qh hr dm) sq
    exact ⟨k,q,h,jk,hh,oh,qh⟩
  rintro ⟨k,q,h,jk,hh,oh,qh⟩
  exact bpo_ratio_grow w prime pt.1 (bpo_ratio w two prime nn hA hB pt jk) hh oh qh

/-- In particular, for d already on the column of two, its whole
    contribution must be a power of four. -/
theorem bpo_column (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (nn : am_mul Q e o n n j) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BPoFamily Q e o A B n n x) (pow : rpow_at Q e o n i d) :
    BPoRatio Q e o A B n x d ↔ ∃ k, rpow_at Q e o j k d := by
  constructor
  · intro hit
    have hd := (tally_input w ((multiplicity_power w prime pow n).1 am_refl)).1
    obtain ⟨m,p,hm,om,dm,sq⟩ := bpo_ratio_square w prime hA hB pt.1 hd hit
    exact bpo_even_power w prime nn pow hm om dm sq
  rintro ⟨k,jk⟩
  exact bpo_ratio w two prime nn hA hB pt jk

#print axioms bpo_ratio_grow
#print axioms bpo_split
#print axioms bpo_exact
#print axioms bpo_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
