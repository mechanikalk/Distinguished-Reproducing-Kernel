import BPyReturn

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

/-- Magnitudes on the retained prime power and on an input avoiding
    that prime multiply to the magnitude at their product. -/
theorem bmd_slice_size (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (hp : CountPrime Q e o p) (power : rpow_at Q e o p k d)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (miss : ¬ CountDvd Q e o p i)
    (di : am_mul Q e o d i j) (dw : BSmSize Q e o G d b)
    (iw : BSmSize Q e o G i a) (ba : am_mul Q e o b a c) : BSmSize Q e o G j c := by
  obtain ⟨hb,x,dx,sx⟩ := dw
  obtain ⟨ha,y,iy,sy⟩ := iw
  obtain ⟨z,jz⟩ := data.1 j (count_mul w (bmo_count w hp.1 power) hi di)
    (aq_live w di (bmo_live w hp.2.1 power) ni)
  have xy := fac p k d i j x y z hp power hi miss di dx iy jz
  refine ⟨count_mul w hb ha ba,z,jz,?_⟩
  rcases sx with xb|bx
  · rcases sy with ya|ay
    · exact .inl (am_congr w xy ba xb ya)
    exact .inr (ag_distrib w ay ba (am_move w xy xb am_refl am_refl)
      (am_zero_right w (cd_axis w hb)))
  rcases sy with ya|ay
  · exact .inr (ad_right w (an_group w) bx ba (am_move w xy am_refl ya am_refl) am_zero_left)
  obtain ⟨r,by',_⟩ := am_total w (cd_axis w hb) y
  have cr := ag_distrib w ay ba by' (am_zero_right w (cd_axis w hb))
  have rz := ad_right w (an_group w) bx by' xy am_zero_left
  exact .inl (an_unique w rz (an_swap w cr))

/-- At j = di the covering multiple is jr. Thus the two weighted
    magnitudes at i and j are d and b times the same r|G(i)|.
    The comparison also holds when the source was excluded. -/
theorem bmd_slice_pay (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t g) (miss : ¬ CountDvd Q e o p t)
    (hl : rc_count Q e o l) (hq : rc_count Q e o q)
    (power : rpow_at Q e o p k d) (dw : BSmSize Q e o G d b)
    (cd : am_mul Q e o c d m) (qb : am_mul Q e o q b n) (mn : Within Q e o m n)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (di : am_mul Q e o d i j)
    (jl : CountDvd Q e o j l)
    (ix : BNpPart Q e o (BSpRough Q e o g (BSmSize Q e o G)) l i x)
    (jy : BNpPart Q e o (BSpRough Q e o t (BSmSize Q e o G)) l j y)
    (cx : am_mul Q e o c x u) (qy : am_mul Q e o q y v) :
    Within Q e o u v := by
  have hd := bmo_count w hp.1 power
  have hj := count_mul w hd hi di
  have nj := aq_live w di (bmo_live w hp.2.1 power) ni
  have hg := count_mul w hp.1 ht pt
  have ng := aq_live w pt hp.2.1 nt
  have size := bmag_size_data w data
  have src := bnp_part w (bsp_rough_data w size hg ng) hl
  have dst := bnp_part w (bsp_rough_data w size ht nt) hl
  obtain ⟨r,hr,jr⟩ := jl
  obtain ⟨s,hs,dr⟩ := cd_mul w hd hr
  have is' := bhc_assoc w (aq_comm w di (cd_axis w hi)) dr jr
  rcases bsp_avoid_cases w hg ng hi with keep|no
  · obtain ⟨old,pi⟩ := (bsp_avoid_more w hp ht pt i).mp keep
    have keep' : BSpAvoid Q e o t j := by
      intro p' prime hit bad
      rcases count_euclid w prime hd hi di hit with left|right
      · have ne : ¬ SameRow Q p p' := fun eq => miss (cd_move w bad (am_rev eq) am_refl)
        exact (multiplicity_support w prime ((multiplicity_power w hp power p').2 ne)).mp
          left am_refl
      exact old p' prime right bad
    obtain ⟨a,iw⟩ := size.1 i hi ni
    obtain ⟨z,hz,ba⟩ := cd_mul w dw.1 iw.1
    have jw := bmd_slice_size w data fac hp power hi ni pi di dw iw ba
    obtain ⟨a',_,sa⟩ := cd_mul w hs iw.1
    obtain ⟨b',_,rz⟩ := cd_mul w hr hz
    have ax := src.2.2 i i a' x hi ni am_refl
      (.inr ⟨s,a,hs,is',.inr ⟨keep,iw⟩,.inl ⟨iw.1,sa⟩⟩) ix
    have by' := dst.2.2 j j b' y hj nj am_refl
      (.inr ⟨r,z,hr,jr,.inr ⟨keep',jw⟩,.inl ⟨hz,rz⟩⟩) jy
    obtain ⟨w',hw,ra⟩ := cd_mul w hr iw.1
    have dx := bhc_assoc w dr ra (am_move w sa am_refl am_refl ax)
    have by'' := packet_commute w ra ba (am_move w rz am_refl am_refl by')
    exact be_mono w hw mn (aq_comm w (am_compose w cd dx cx) (cd_axis w hw))
      (aq_comm w (am_compose w qb by'' qy) (cd_axis w hw))
  have xo := src.2.2 i i x o hi ni am_refl ix
    (.inr ⟨s,o,hs,is',.inl ⟨no,am_refl⟩,.inl ⟨rc_null am_refl,am_zero_right w (cd_axis w hs)⟩⟩)
  have uo := (am_zero w cx).mpr (.inr xo)
  exact ⟨v,count_mul w hq (bnp_count w jy) qy,an_swap w ((rc_add_zero w uo).mpr am_refl)⟩

#print axioms bmd_slice_size
#print axioms bmd_slice_pay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
