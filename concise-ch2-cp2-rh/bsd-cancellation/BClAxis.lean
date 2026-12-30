import BClAxisPrime
import BClAxisRoot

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

/-- The only hit on the original collision grid is the origin.
    Both coordinates are tested on the same conic and the same prime. -/
theorem bcl_axis_conic (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (hp : CountPrime Q e o p) (pv : ¬ CountDvd Q e o p v)
    (dp : IntrinsicSum Q d e p) (vd : ¬ CountDvd Q e o v d)
    (az : SameRow Q A o) (sq : am_mul Q e o p p m)
    (read : CountRead Q e o (BCvHit Q e o A p) m k l) : Within Q e o k e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have op : Smaller Q e o o p := ⟨p,hp.1,hp.2.1,(zero p).1⟩
  have grid := bq_grid w hp.1 hp.2.1 sq
  obtain ⟨j,_,_,_,_,index⟩ := grid.2 o o (rc_null am_refl) (rc_null am_refl) op op
  have single : ∀ i, BQSeen Q e o (BCvHit Q e o A p) m i → SameRow Q j i := by
    intro i seen
    obtain ⟨x,y,hx,hy,xp,yp,cell,a,b,c,r,s,t,xx,xy,yy,ab,rc,sa,hit⟩ :=
      bcv_conic_cell w grid seen
    have hs := count_add w (count_add w (count_mul w hx hx xx) (count_mul w hx hy xy) ab)
      (count_mul w hy hy yy) rc
    have ps := bam_gap w hp hs (.inl (am_rev ((rc_add_zero w az).mp sa))) hit
    have yo := bcl_axis_ordinate w two three hp pv dp vd hx hy yp xx xy yy ab rc ps
    obtain ⟨q,cb⟩ := (an_group w).reversible.toProbeSum.total c b
    have qa := an_swap w (az_rotate w ab (an_swap w cb) rc)
    have xo := bcl_axis_ordinate w two three hp pv dp vd hy hx xp yy
      (aq_comm w xy (cd_axis w hy)) xx cb qa ps
    exact index i x y (am_rev xo) (am_rev yo) cell
  refine bcv_conic_pack (R:=fun _ z => SameRow Q o z) w (count_one w) read ?_ ?_
  · intro i _
    exact ⟨⟨o,rc_null am_refl,⟨e,count_one w,am_one_live w,(zero e).1⟩,am_refl⟩,
      fun _ _ ou ov => am_trans (am_rev ou) ov,fun _ _ ou uv => am_trans ou uv⟩
  exact fun i j _ hi hj _ _ => am_trans (am_rev (single i hi)) (single j hj)

/-- The same affine count used by the coefficient gives a box of radius
    two for three times the trace. This forces the trace itself to vanish. -/
theorem bcl_axis_trace (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (hp : CountPrime Q e o p) (pv : ¬ CountDvd Q e o p v)
    (dp : IntrinsicSum Q d e p) (vd : ¬ CountDvd Q e o v d)
    (az : SameRow Q A o) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a) : SameRow Q a o := by
  have hu := rc_succ (count_one w) two
  have hv := count_prime_three w two three
  obtain ⟨ha,m,c,_,sq,scan,ca⟩ := bcv_trace w hA hB hh hp keep fp
  obtain ⟨k,_,pairs⟩ := bcv_read w hp hA (count_mul w hp.1 hp.1 sq)
  have cost := bcv_total w hA hB hp two three sq scan pairs
  have ke := bcl_axis_conic w two three hp pv dp vd az sq pairs
  obtain ⟨y,_,uk⟩ := cd_mul w hu (count_read_counts w pairs).2.1
  obtain ⟨z,va,_⟩ := am_total w (cd_axis w hv.1) a
  have yu := be_mono w hu ke uk (am_one_right w (cd_axis w hu))
  have box := be_extent w yu (bcv_signs w hp.1 ha two hv.1 ca cost va uk)
  have null := (bcv_null w hv (whole_mul w (.inl hv.1) ha va)).mpr ⟨a,ha,va⟩
  have zo := bgd_blank w hv box ⟨e,count_one w,am_one_live w,three⟩ null
  exact ((am_zero w va).mp zo).resolve_left hv.2.1

/-- With zero linear coefficient, every additional positive support
    misses a retained prime whose actual coefficient vanishes. -/
theorem bcl_axis (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (az : SameRow Q A o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
      BUCoeff Q e o A B h p o := by
  obtain ⟨hh,⟨u,two,_,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨v,three⟩ := (an_group w).reversible.toProbeSum.total u e
  obtain ⟨p,d,hp,pt,keep,pv,_,dp,vd⟩ := bcl_axis_prime w two three hh nh ht nt
  obtain ⟨a,fp⟩ := (bu_reading w hA hB mask).1.1 p hp.1 hp.2.1
  have ao := bcl_axis_trace w hA hB hh two three hp pv dp vd az keep fp
  exact ⟨p,hp,pt,keep,bu_move w fp am_refl ao⟩

#print axioms bcl_axis_conic
#print axioms bcl_axis_trace
#print axioms bcl_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
