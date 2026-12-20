import AbcBucketEntry
import AbcBucketCode
import AbcBucketIndices
import AbcBucketLength

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- One bound for all entries at the fixed exponent up to the
    power cutoff. L can be chosen before the height threshold. -/
def AbcBucketSparse (Q : X → X → Prop) (e o k m v : X) : Prop :=
  ∀ L, rc_count Q e o L →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∃ W G, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o L W G ∧
          Smaller Q e o G Y ∧ AbcAtMost Q e o W (AbcCeilingLight Q e o m v k Y)

/-- The label base is B^(3k). At position z the radical now fits
    below B^(3(t-z)). One common code budget covers every position. -/
theorem abc_bucket_sparse (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (hu : rc_count Q e o u)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hv : rc_count Q e o v)
    (indices : AbcBucketIndices Q e o k u m v d) : AbcBucketSparse Q e o k m v := by
  obtain ⟨A,T,J,F,N,I,two,three,five,Tk,nf,Nu,IJ,ku,_,hN,eN⟩ := indices
  have law := an_group w
  have hA := rc_succ (count_one w) two
  have hT := rc_succ hA three
  obtain ⟨q,hq,Tm⟩ := cd_mul w hT hm
  have hF := count_mul w hT hk Tk
  have nF := aq_live w Tk (roc_live w hA three) nk
  obtain ⟨l,E,hl,nl,hE,Jl,over⟩ := abc_bucket_length w two three five hq hF
  obtain ⟨t,ht,ml⟩ := cd_mul w hm hl
  obtain ⟨x,hx,ul⟩ := cd_mul w hu hl
  obtain ⟨s,_,nx⟩ := cd_mul w hN hx
  have se := ad_right w law IJ (am_compose w Nu ul nx) Jl ml
  have xs := abc_mul_mono w (count_one w) hx eN (abc_within_self w x) am_one_left nx
  have xt := within_trans w xs ⟨E,hE,se⟩
  obtain ⟨h,hh,Tt⟩ := cd_mul w hT ht
  have ql := am_compose w Tm ml Tt
  obtain ⟨r,tt⟩ := law.reversible.toProbeSum.total t t
  have rt := ad_right w law three ((ri_double w two).mpr tt) am_one_left Tt
  obtain ⟨W,V,hW,hV,We,Ve⟩ := abc_bucket_places w ht (aq_live w ml nm nl) tt rt
  obtain ⟨g,hg,Tl⟩ := cd_mul w hT hl
  have mg := aq_comm w (am_compose w Tl (aq_comm w ml (cd_axis w hl)) Tt) (cd_axis w hm)
  obtain ⟨y,hy,kx⟩ := cd_mul w hk hx
  have vl := am_compose w ku ul kx
  obtain ⟨b,_,Ty⟩ := cd_mul w hT hy
  have Fx := am_compose w Tk kx Ty
  have vg := aq_comm w (am_compose w Tl (aq_comm w vl (cd_axis w hl)) Ty) (cd_axis w hv)
  intro L hL
  have Vh : Smaller Q e o V h := ⟨e,count_one w,am_one_live w,Ve⟩
  obtain ⟨Z,hZ,nZ,room⟩ := abc_ceiling_room w two hh hh hV Vh L hL
  refine ⟨Z,hZ,nZ,?_⟩
  intro Y hY ZY
  obtain ⟨B,H,U,G,hB,AB,hBt,bh,yH,bV,hU,nU,LU,GY⟩ := room Y hY ZY
  have eB := (abc_slot_split w hB (count_one w) (count_one w) two AB).1
  have nB := abc_digits_base_live w eB
  obtain ⟨R,bF,hR,nR,_⟩ := abc_power w hB nB hF
  have eR := (abc_order w hR (count_one w)).resolve_left
    (fun Re => read_no_back w eB (within_trans w (abc_radix_bound w nF hB nB bF) Re))
  obtain ⟨X',rx,_⟩ := abc_power w hR nR hx
  have bb := abc_power_iterate w bF rx Fx
  obtain ⟨C,bw,hC,_⟩ := abc_power w hB nB hW
  refine ⟨U,G,hU,nU,LU,GY,abc_bucket_code w (l := l) two hB hR hC ((rpow_step w bw We).mp bV) ?_⟩
  intro a' b' j hit
  have raised := abc_bucket_scale w hY hg mg vg hit
  have jX := abc_ceiling_label w hB nB (roc_live w hV Ve) bh bb hY yH raised
  exact abc_bucket_entry w hk nk hl nl hq hN ht two three Tk nf ql Tt tt rt Ve We xt nx
    se over hB AB hBt bh bw bF eR rx yH hY hit.1 jX

#print axioms AbcBucketSparse
#print axioms abc_bucket_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
