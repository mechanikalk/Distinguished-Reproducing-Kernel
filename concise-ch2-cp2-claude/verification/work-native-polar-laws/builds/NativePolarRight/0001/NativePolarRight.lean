import NativePolarConjugation

/-! Scale the chord between the opposite unit and a vertical intercept
from both endpoints. Complementary parameters lead to the same
column. Comparing the heights gives right distributivity over a sum
of one. Left division reduces other nonzero sums to this one. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite)
variable {X : Type} {Q : X → X → Prop} {e f i x a b c u v w o : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)

include p in
private theorem right_zero (hx : Radial Q e x) (ho : Origin Q o) : Times Q e f x o o :=
  ⟨x,e,p.on_axis hx ho,p.on_axis (.inl rfl) ho,hx⟩

include p r pr

theorem unit_right_dist (hb : ¬ Box Q) (hs : Plus Q e f a b e)
    (ha : Times Q e f a x u) (hb' : Times Q e f b x v) : Plus Q e f u v x := by
  obtain ⟨z,ho⟩ := r.origin
  have rays := p.full_rays r pr
  have ar := ((p.vertical ho).mpr hs).axes.1
  have br := ((p.vertical ho).mpr hs).axes.2.1
  have xr : Radial Q e x := by obtain ⟨_,_,_,g,_⟩ := ha; exact g.2.1
  have ur := product_axis ha
  have vr := product_axis hb'
  obtain ⟨m,hm⟩ := p.sum_exists ho ur vr
  suffices m=x from this ▸ hm
  apply p.axis_stable r hm.1 xr
  intro diff
  have xn : ¬ Origin Q x := by
    intro zero
    have vz := rays.single (p.right_zero br zero) hb'
    exact diff ((p.single ho hm (p.plus_zero ur (vz ▸ zero))).trans
      (rays.single ha (p.right_zero ar zero)))
  have bn : ¬ Origin Q b := by
    intro zero
    have ae := p.single ho (p.plus_zero ar zero) hs
    have vz : Origin Q v := fun t hit =>
      (p.factors_nonzero r pr hb' (fun h => h t hit)).1 zero
    exact diff ((p.single ho hm (p.plus_zero ur vz)).trans
      (rays.single (ae ▸ ha) (p.one_times xr)))
  have er : Radial Q e e := .inl rfl
  obtain ⟨j,hj⟩ := p.solve ho er (zero_axis ho)
  have jr := ((p.vertical ho).mpr hj).axes.2.1
  obtain ⟨k,hk⟩ := p.product_exists r pr br jr
  have kr := product_axis hk
  obtain ⟨y,hy,hny⟩ := p.mul_neg_one r pr ⟨z,ho,hj⟩ hk
  have bk : Plus Q e f b k z := p.zero_unique hy ho ▸ hny
  have kn : ¬ Origin Q k := fun h => bn ((p.single ho bk (p.plus_zero br h)) ▸ ho)
  obtain ⟨l,hl⟩ := p.sum_exists ho kr er
  have ka := p.add_assoc r pr hb (p.commute ho bk) (p.commute ho hs)
    (p.commute ho (p.plus_zero ar ho)) hl
  have ja : Plus Q e f j a k := p.exchange ho (p.commute ho hj) (ka.symm ▸ hl)
    (p.commute ho (p.plus_zero kr ho))
  obtain ⟨n,hn⟩ := p.solve ho xr (zero_axis ho)
  have nr := ((p.vertical ho).mpr hn).axes.2.1
  obtain ⟨q,hq⟩ := p.product_exists r pr br nr
  have qr := product_axis hq
  have vq := p.left_dist r pr hb hn hb' hq (p.right_zero br ho)
  obtain ⟨h,hh⟩ := p.sum_exists ho xr qr
  have je : Q j e := by
    have prod := p.times_one r jr
    obtain ⟨_,he,_,_,test⟩ := r
    exact (test e j er jr).mpr ⟨j,he.symm ▸ prod,z,ho,hj⟩
  obtain ⟨t,ht,xt⟩ := p.radial_hit r pr xr xn
  obtain ⟨W,hW⟩ := p.make e t er ht
  obtain ⟨V,hV⟩ := p.make t e ht er
  obtain ⟨B,hB⟩ := p.make z x (zero_axis ho) xr
  have A := p.on_axis jr ho
  have jW := p.grid.reverse _ _ jr ((hW.2.2.1 j jr).mp (p.grid.reverse _ _ er je))
  have xV := p.grid.reverse _ _ xr ((hV.2.2.1 x xr).mp (p.grid.reverse _ _ ht xt))
  have BW := p.grid.swap _ _ _ _ _ _ _ _ (p.on_axis xr ho) hV hB hW (.inl ho) xV
  obtain ⟨D,hD⟩ := p.make e x er xr
  obtain ⟨L,hL⟩ := p.make a u ar ur
  obtain ⟨P,hP⟩ := p.make k u kr ur
  obtain ⟨J,hJ⟩ := p.make j n jr nr
  obtain ⟨K,hK⟩ := p.make k q kr qr
  obtain ⟨T,hT⟩ := p.make k h kr hh.1
  have left {s : X} (h : Radial Q e s) := p.commute ho (p.plus_zero h ho)
  have PW : Q P W := p.grid.lines _ _ _ _ _ _ _ (.inl jr) jW BW
    ⟨_,_,_,_,_,_,A,hD,p.commute ho hj,left xr,hB⟩
    ⟨ar,_,_,_,_,hD,p.times_one r ar,ha,hL⟩
    ⟨_,_,_,_,_,_,A,hL,ja,left ur,hP⟩
  have TW : Q T W := p.grid.lines _ _ _ _ _ _ _ (.inr jr) BW jW
    ⟨_,_,_,_,_,_,hB,hJ,left jr,hn,A⟩
    ⟨br,_,_,_,_,hJ,hk,hq,hK⟩
    ⟨_,_,_,_,_,_,hB,hK,left kr,hh,hT⟩
  have uh := p.column_height r pr hb hW
    (fun g => g x (p.grid.reverse _ _ ht xt)) hP hT kn PW TW
  exact diff (p.add_assoc r pr hb (uh.symm ▸ hh) (p.commute ho vq) hm (p.plus_zero xr ho))

theorem right_dist (hb : ¬ Box Q) (hs : Plus Q e f a b c) (ha : Times Q e f a x u)
    (hb' : Times Q e f b x v) (hc : Times Q e f c x w) : Plus Q e f u v w := by
  obtain ⟨o,ho⟩ := r.origin
  have rays := p.full_rays r pr
  have ar := ((p.vertical ho).mpr hs).axes.1
  have br := ((p.vertical ho).mpr hs).axes.2.1
  have xr : Radial Q e x := by obtain ⟨_,_,_,g,_⟩ := ha; exact g.2.1
  obtain ⟨m,hm⟩ := p.sum_exists ho (product_axis ha) (product_axis hb')
  suffices m=w from this ▸ hm
  apply p.axis_stable r hm.1 (product_axis hc)
  intro diff
  have cn : ¬ Origin Q c := by
    intro zero
    obtain ⟨j,hj⟩ := p.solve zero (.inl rfl) (zero_axis zero)
    have opp : Opposite Q e f e j := ⟨c,zero,hj⟩
    have jr := ((p.vertical zero).mpr hj).axes.2.1
    obtain ⟨q,hq⟩ := p.product_exists r pr ar jr
    obtain ⟨_,hz,k⟩ := p.mul_neg_one r pr opp hq
    have qb := p.cancel zero ((p.zero_unique hz zero) ▸ k) hs
    have ja : Times Q e f j a b := qb ▸ p.minus_one_central r pr hb opp hq
    obtain ⟨l,hl⟩ := p.product_exists r pr jr (product_axis ha)
    have ju : Times Q e f j u v := (p.mul_assoc r pr hb ja ha hb' hl).symm ▸ hl
    obtain ⟨_,ht,hu⟩ := p.neg_one_mul r pr hb opp ju
    have wz : Origin Q w := fun t hit =>
      (p.factors_nonzero r pr hc (fun h => h t hit)).1 zero
    exact diff ((p.single ho hm hu).trans (p.zero_unique ht wz))
  obtain ⟨s,sr,cs,_⟩ := p.divide pr hs.1 cn ar
  obtain ⟨t,tr,ct,_⟩ := p.divide pr hs.1 cn br
  obtain ⟨k,hk⟩ := p.sum_exists ho sr tr
  obtain ⟨l,hl⟩ := p.product_exists r pr hs.1 hk.1
  have lc := p.single ho (p.left_dist r pr hb hk cs ct hl) hs
  have ke := cancel_factor rays cn (lc ▸ hl) (p.times_one r hs.1)
  obtain ⟨q,hq⟩ := p.product_exists r pr sr xr
  obtain ⟨n,hn⟩ := p.product_exists r pr tr xr
  obtain ⟨_,cq⟩ := p.product_exists r pr hs.1 (product_axis hq)
  obtain ⟨_,cn'⟩ := p.product_exists r pr hs.1 (product_axis hn)
  have cu : Times Q e f c q u := (p.mul_assoc r pr hb cs hq ha cq).symm ▸ cq
  have cv : Times Q e f c n v := (p.mul_assoc r pr hb ct hn hb' cn').symm ▸ cn'
  exact diff (p.single ho hm
    (p.left_dist r pr hb (p.unit_right_dist r pr hb (ke ▸ hk) hq hn) cu cv hc))

#print axioms unit_right_dist
#print axioms right_dist
end Concise.NativeIncidenceDiagram.PencilMoves
