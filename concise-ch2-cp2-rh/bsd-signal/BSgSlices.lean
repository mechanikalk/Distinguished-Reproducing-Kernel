import BSgLater
import BSgLate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h i d a t n s l r : X} {G H : X → X → Prop}

/-- Transfer one later successful test to the two slices at the same
    mask. The nonunit slice has a blank at one, the base slice a unit. -/
theorem bsg_slices (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (da : G d a) (na : ¬ SameRow Q a o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t) :
    ¬ SameRow Q d e → ∀ j k, rc_count Q e o j → ¬ SameRow Q j o →
      IntrinsicSum Q i j k → BOFades Q e o (BUCoeff Q e o A B h) k →
      BRvCross Q e o (BSlSlice Q e o d t G) (BSlSlice Q e o e t G) := by
  intro ne j k hj nj ij fade
  have one := bk_unit w (bu_start am_refl am_refl) path
  have lo := (bsl_active w hA hB mask path hd nd da na).2.2.2.2 t ht nt dt
  have hi := (bsl_active w hA hB mask path (count_one w) (am_one_live w) one
    (am_one_live w)).2.2.2.2 t ht nt ⟨t,ht,am_one_left⟩
  exact bsg_later w lo.1 hi.1
    (.inr ⟨fun ⟨_,hx,dx⟩ => ne (factor_one w hd hx dx).1,am_refl⟩)
    (bsl_seed w (count_one w) one t) nj
    ((lo.2.2.1 j k hj ij).mpr fade) ((hi.2.2.1 j k hj ij).mpr fade)

/-- Apply the same test to the aligned dyadic difference. The positive
    predecessor depth makes its multiplier nonzero. -/
theorem bsg_difference (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i H) (il : IntrinsicSum Q i e l)
    (ni : ¬ SameRow Q i o) :
    ∀ j k, rc_count Q e o j → ¬ SameRow Q j o →
      IntrinsicSum Q l j k → BOFades Q e o (BUCoeff Q e o A B h) k →
      BRvCross Q e o (BMoGap Q e o n d t (BODiv Q e o H))
        (BSlSlice Q e o e t (BODiv Q e o H)) := by
  intro j k hj nj lj fade
  obtain ⟨dst,_,_,_,_,_,_,_,_,_,_,transfer⟩ := bmo_read w two prime hA hB mask pow nt path il
  have hd := bmo_count w prime.1 pow
  have ht := count_mul w prime.1 hd nt
  have live := aq_live w nt (ri_two_live w two) (bmo_live w (ri_two_live w two) pow)
  have miss : ¬ CountDvd Q e o n e := fun ⟨_,hx,nx⟩ => prime.2.2.1 (factor_one w prime.1 hx nx).1
  have blank : BMoGap Q e o n d t (BODiv Q e o H) e o :=
    ⟨o,o,.inr ⟨miss,am_refl⟩,.inr ⟨fun te => miss (cd_trans w ⟨d,hd,nt⟩ te),am_refl⟩,
      (rc_add_zero w am_refl).mpr am_refl⟩
  have one := bk_unit w (bu_start am_refl am_refl) (bo_more path il)
  have hi := (bsl_active w hA hB mask (bo_more path il) (count_one w) (am_one_live w) one
    (am_one_live w)).2.2.2.2 t ht live ⟨t,ht,am_one_left⟩
  exact bsg_later w dst hi.1 blank (bsl_seed w (count_one w) one t) nj
    ((transfer ni j k hj lj).mpr fade) ((hi.2.2.1 j k hj lj).mpr fade)

/-- The cutoff and prime determine the first active power and a common
    mask before the later pass and signed multiplier are chosen. -/
def BSgMoving (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i r p : X) : Prop :=
  ∃ d a t, BSlFirst Q e o G p d a ∧ Smaller Q e o r d ∧ BACovers Q e o r t ∧
    rc_count Q e o t ∧ ¬ SameRow Q t o ∧ CountDvd Q e o d t ∧
    ∀ j k, rc_count Q e o j → ¬ SameRow Q j o → IntrinsicSum Q i j k → BOFades Q e o F k →
      ∀ b, Whole Q e o b → ∃ N x y z, rc_count Q e o N ∧ Smaller Q e o r N ∧
        BOTotal Q e o (BSlSlice Q e o d t G) N x ∧ BOTotal Q e o (BSlSlice Q e o e t G) N y ∧
        am_mul Q e o b x z ∧ Smaller Q e o y z

/-- Omit the prime factors of a common multiple through the prescribed
    cutoff. Enlarge that multiple by the first active power. The two
    slices can then reverse order only beyond the cutoff. -/
theorem bsg_moving (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) :
    BVOutside Q e o (BSgMoving Q e o (BUCoeff Q e o A B h) G i r) := by
  obtain ⟨m,hm,nm,all⟩ := count_common_multiple w hr
  refine bv_map (bv_join w (bsl_first w hA hB mask nh path) (bv_keep hm nm)) ?_
  rintro p hp ⟨⟨d,a,first⟩,miss⟩
  obtain ⟨hd,nd,pd,_⟩ := bsl_prime w hp first
  have rp := (bds_bound w (.inl hp.1) hr).resolve_right
    (fun pr => miss (all p hp.1 hp.2.1 pr))
  have rd := bh_up w rp (divisor_within w hp.1 nd pd)
  have ne : ¬ SameRow Q d e := by
    intro de
    obtain ⟨x,hx,px⟩ := cd_move w pd am_refl de
    exact hp.2.2.1 (factor_one w hp.1 hx px).1
  obtain ⟨t,ht,dm⟩ := cd_mul w hd hm
  have nt := aq_live w dm nd nm
  have dt : CountDvd Q e o d t := ⟨m,hm,dm⟩
  have cover : BACovers Q e o r t := fun q hq nq qr =>
    cd_trans w (all q hq nq qr) ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
  refine ⟨d,a,t,first,rd,cover,ht,nt,dt,?_⟩
  intro j k hj nj ij fade b hb
  obtain ⟨N,x,y,z,hN,_,nx,ny,bx,yz⟩ :=
    bsg_slices w hA hB mask path hd nd first.1 first.2.1 ht nt dt ne j k hj nj ij fade b hb
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  exact ⟨N,x,y,z,hN,bsg_late w data one hr cover hd rd hN nx ny bx yz,nx,ny,bx,yz⟩

#print axioms bsg_slices
#print axioms bsg_difference
#print axioms BSgMoving
#print axioms bsg_moving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
