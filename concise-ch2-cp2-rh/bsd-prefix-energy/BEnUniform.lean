import BRcReturn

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
variable {E₀ : X → Prop}


/-- Read a bounding row along the very same additions. -/
theorem ben_scan_bound (w : rw_marked Q e o f M D P)
    (bound : ∀ j x, rc_count Q e o j → ¬ SameRow Q j o → F j x →
      ∃ y, H j y ∧ Box Q e o x y)
    (scan : BOScan Q e o F o n a) :
    ∃ b, BOScan Q e o H o n b ∧ Box Q e o a b := by
  refine scan (fun i u => ∃ v, BOScan Q e o H o i v ∧ Box Q e o u v) ?_ ?_
  · intro i u io uo
    exact ⟨o,bo_start io am_refl,o,rc_null am_refl,bo_inside w,.inl uo⟩
  rintro i j u z hi ⟨v,old,box⟩ ij step
  have hj := rc_succ hi ij
  obtain ⟨hit,x,entry,ux⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨y,part,xy⟩ := bound j x hj (roc_live w hi ij) entry
  obtain ⟨b,vy⟩ := (an_group w).reversible.toProbeSum.total v y
  exact ⟨b,bo_next hi old ij (.inl ⟨hit,y,part,vy⟩),be_plus w box xy ux vy⟩

/-- Keep the multiplier selected by the divisor when taking each magnitude. -/
theorem ben_slice_bound (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (scan : BOScan Q e o (BSpSlice Q e o G l) o i a) :
    ∃ b, BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o i b ∧
      Box Q e o a b := by
  refine ben_scan_bound w ?_ scan
  rintro j x hj nj ⟨q,u,hq,jq,entry,qu⟩
  obtain ⟨v,hv,sign⟩ : ∃ v, rc_count Q e o v ∧
      (SameRow Q u v ∨ IntrinsicSum Q v u o) := by
    rcases data.2.1 j u hj nj entry with pos|⟨v,hv,vu⟩
    · exact ⟨u,pos,.inl am_refl⟩
    exact ⟨v,hv,.inr vu⟩
  obtain ⟨y,_,qv⟩ := cd_mul w hq hv
  exact ⟨y,⟨q,v,hq,jq,⟨hv,u,entry,sign⟩,qv⟩,
    bq_box_mul w ⟨q,hq,bo_inside w,.inl am_refl⟩ ⟨v,hv,bo_inside w,sign⟩ qu qv⟩

/-- Every prefix in the magnitude total through i is bounded by the
    final magnitude prefix through n. -/
theorem ben_subtotal (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l)
    (last : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n v)
    (hi : rc_count Q e o i) (small : Within Q e o i n)
    (total : BOTotal Q e o (BSpSlice Q e o (BSmSize Q e o G) l) i b) :
    rc_count Q e o v ∧ ∀ u, am_mul Q e o i v u → Within Q e o b u := by
  have part : ∀ j x, BSpSlice Q e o (BSmSize Q e o G) l j x →
      BNpPart Q e o (BSmSize Q e o G) l j x := by
    rintro j x ⟨q,y,hq,jq,entry,qy⟩
    exact .inr ⟨q,y,hq,jq,entry,.inl ⟨entry.1,qy⟩⟩
  have finalScan := bsx_scan part last
  have sums : BOTotal Q e o (BNpPart Q e o (BSmSize Q e o G) l) i b :=
    bsx_scan (F:=BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o)
      (G:=BOScan Q e o (BNpPart Q e o (BSmSize Q e o G) l) o)
      (fun _ _ scan => bsx_scan part scan) total
  have src := bnp_part w (bmag_size_data w data) hl
  have pos : ∀ j x, rc_count Q e o j → ¬ SameRow Q j o →
      BNpPart Q e o (BSmSize Q e o G) l j x → rc_count Q e o x :=
    fun _ _ _ _ => bnp_count w
  refine ⟨(bsz_flat_mono w src pos hn hn (bo_inside w) finalScan finalScan).1,?_⟩
  intro u iv
  obtain ⟨x,first⟩ := bo_exists w src (rc_null am_refl) hi
  obtain ⟨hx,xv⟩ := bsz_flat_mono w src pos hi hn small first finalScan
  obtain ⟨y,_,ix⟩ := cd_mul w hi hx
  exact within_trans w (bcl_ceiling w src pos hi first sums ix) (be_mono w hi xv ix iv)

/-- One late endpoint controls the signed totals at all earlier indices.
    Below the threshold c, k times the number of prefixes is at most k c.
    Beyond c, relative cancellation applies directly at the earlier index. -/
theorem ben_uniform (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (rel : BHsRelative Q e o G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ n l v nv, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
      BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n v →
      am_mul Q e o n v nv →
      ∀ i a ka, rc_count Q e o i → Within Q e o i n →
        BOTotal Q e o (BSpSlice Q e o G l) i a →
        am_mul Q e o k a ka → Box Q e o ka nv := by
  intro k hk nk
  obtain ⟨c,hc,late⟩ := rel k hk nk
  obtain ⟨b,hb,kc⟩ := cd_mul w hk hc
  refine ⟨b,hb,?_⟩
  intro n l v nv hn _nn bn hl nl _cover last prod i a ka hi small read scale
  obtain ⟨d,size,box⟩ := ben_scan_bound
    (F:=BOScan Q e o (BSpSlice Q e o G l) o)
    (H:=BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o)
    w (fun _ _ _ _ => ben_slice_bound w data) read
  obtain ⟨hv,ceiling⟩ := ben_subtotal w data hn hl last hi small size
  obtain ⟨u,hu,iv⟩ := cd_mul w hi hv
  have du := ceiling u iv
  have reverse := ah_reverse w (cd_axis w hv) prod
  rcases bds_bound w (.inl hi) hc with ci|ic
  · have ni : ¬ SameRow Q i o := fun io =>
      read_no_back w ci ⟨c,hc,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
    obtain ⟨g,hg,_,cg⟩ := ci
    have paid := late i l a d ka hi ni ⟨g,hg,cg⟩ hl nl read size scale
    exact be_extent w (within_trans w du
      (be_mono w hv small (ah_reverse w (cd_axis w hv) iv) reverse)) paid
  obtain ⟨j,_,ki⟩ := cd_mul w hk hi
  obtain ⟨y,_,ku⟩ := cd_mul w hk hu
  have jn := within_trans w (be_mono w hk ic ki kc) bn
  have vy := ah_reverse w (cd_axis w hv) (am_compose w ki iv ku)
  exact be_extent w (be_mono w hv jn vy reverse)
    (bq_box_mul w ⟨k,hk,bo_inside w,.inl am_refl⟩ (be_extent w du box) scale ku)

#print axioms ben_scan_bound
#print axioms ben_slice_bound
#print axioms ben_subtotal
#print axioms ben_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
