import BYcUpperPoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G H I : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z A B h g g' N : X}

/-- At a covered positive index the positive part of a magnitude
    slice is the magnitude times the actual quotient. -/
theorem byc_upper_read (w : rw_marked Q e o f M D P)
    (src : BOData Q e o (BNpPart Q e o (BSmSize Q e o F) l))
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hq : rc_count Q e o q) (nq : am_mul Q e o n q l)
    (nx : BSmSize Q e o F n x) (na : BNpPart Q e o (BSmSize Q e o F) l n a) :
    am_mul Q e o q x a := by
  obtain ⟨u,_,qx⟩ := cd_mul w hq nx.1
  have ua := src.2.2 n n u a hn nn am_refl (.inr ⟨q,x,hq,nq,nx,.inl ⟨nx.1,qx⟩⟩) na
  exact am_move w qx am_refl am_refl ua

/-- Adding p to the mask costs at most the depth i times the new
    magnitude sum after clearing. Each multiple p j uses its own j.
    Cancelling that allowance leaves (p − i) times the new sum
    bounded by p times the original sum. -/
theorem byc_upper (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (_nh : ¬ SameRow Q h o)
    (hg : rc_count Q e o g) (_ng : ¬ SameRow Q g o)
    (hp : CountPrime Q e o p) (_pg : ¬ CountDvd Q e o p g)
    (_ph : ¬ CountDvd Q e o p h) (prod : am_mul Q e o p g g')
    (path : BORepeat Q e o (BUCoeff Q e o A B g) i G)
    (next : BORepeat Q e o (BUCoeff Q e o A B g') i H)
    (hi : rc_count Q e o i) (_hd : rc_count Q e o d) (di : IntrinsicSum Q d i p)
    (_hN : rc_count Q e o N) (hl : rc_count Q e o l) (cover : BACovers Q e o N l)
    (sumG : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o N x)
    (sumH : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o H) l) o N y)
    (dY : am_mul Q e o d y u) (pX : am_mul Q e o p x v) : Within Q e o u v := by
  have hg' := count_mul w hp.1 hg prod
  have data := (bo_layer w (bu_data w (bu_law w hA hB hg)) path).2
  have out := (bo_layer w (bu_data w (bu_law w hA hB hg')) next).2
  have src := bnp_part w (bmag_size_data w data) hl
  have dst := bnp_part w (bmag_size_data w out) hl
  have part : ∀ (U : X → X → Prop) j x, BSpSlice Q e o (BSmSize Q e o U) l j x →
      BNpPart Q e o (BSmSize Q e o U) l j x := by
    rintro U j x ⟨q,y,hq,jq,entry,qy⟩
    exact .inr ⟨q,y,hq,jq,entry,.inl ⟨entry.1,qy⟩⟩
  have left := bsx_scan (part G) sumG
  have right := bsx_scan (part H) sumH
  obtain ⟨s,iy,more⟩ := bmd_slice_scan w hi right
  obtain ⟨_,py,_⟩ := am_total w (cd_axis w hp.1) y
  obtain ⟨_,vs⟩ := (an_group w).reversible.toProbeSum.total v s
  refine be_skip w (ad_right w (an_group w) di dY iy py) vs ?_
  refine bws_pack (R:=fun n j => am_mul Q e o p j n) w src dst (bmd_slice_data w dst hi)
    ?_ hp.1 left right more ?_ (fun _ _ _ _ pa pb ab => am_congr w pa pb am_refl ab) pX py vs
  · rintro j y _ _ ⟨x,entry,ix⟩
    exact count_mul w hi (bnp_count w entry) ix
  intro n a b hn nn nN na nb
  obtain ⟨q,hq,nq⟩ := cover n hn nn nN
  obtain ⟨r,nr⟩ := (bmag_size_data w data).1 n hn nn
  obtain ⟨t,nt⟩ := (bmag_size_data w out).1 n hn nn
  have qr := byc_upper_read w src hn nn hq nq nr na
  have qt := byc_upper_read w dst hn nn hq nq nt nb
  rcases cd_decide w hp.1 hn with hit|miss
  · have col := byc_upper_column w hA hB mask hg hp prod next
    obtain ⟨j,hj,nj,pj,bound⟩ := byc_upper_multiple w out (bsp_factor w hA hB hg' next)
      hp col hn nn hit
    have jn := divisor_within w hj nn ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩
    refine .inr ⟨j,hj,nj,within_trans w jn nN,pj,?_⟩
    rintro z c m k ⟨u,ju,iu⟩ pa pb cz
    obtain ⟨d,hd,pq⟩ := cd_mul w hp.1 hq
    have jd := bhc_assoc w (aq_comm w pj (cd_axis w hj)) pq nq
    obtain ⟨x,jx⟩ := (bmag_size_data w out).1 j hj nj
    have dx := byc_upper_read w dst hj nj hd jd jx ju
    obtain ⟨y,_,ix⟩ := cd_mul w hi jx.1
    have mz := be_mono w hd (bound x t y jx nt ix) (am_compose w pq qt pb)
      (packet_commute w ix dx iu)
    exact within_trans w mz ⟨c,count_mul w hp.1 (bnp_count w na) pa,an_swap w cz⟩
  have rt := byc_upper_same w hA hB hg hp prod path next n r t hn nn miss nr nt
  exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w qt qr am_refl (am_rev rt))⟩

#print axioms byc_upper_read
#print axioms byc_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
