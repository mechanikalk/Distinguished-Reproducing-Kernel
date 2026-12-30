import BXdCut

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

/-- Signed change at a single endpoint. The period can be chosen after
    the endpoint. The only inputs from the unfiltered row are earlier
    totals and the defining equality for the difference. -/
theorem bxd_change (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (base : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hc : rc_count Q e o c)
    (hi : rc_count Q e o i) (hl : rc_count Q e o l)
    (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
      BOTotal Q e o (BODiv Q e o F) i u → BEBox Q e o k r i u ∨
        ∀ y, am_mul Q e o k u y → Box Q e o y c)
    (save : ∀ s, BOScan Q e o (BXdDiv Q e o t) o n s →
      ∀ x y z q, am_mul Q e o c s x → am_mul Q e o m x y →
      am_mul Q e o t i q → am_mul Q e o q n z → Within Q e o y z)
    (ratio : ∀ x y z u v, am_mul Q e o t r x → am_mul Q e o t i y →
      am_mul Q e o m r z → IntrinsicSum Q x y u → IntrinsicSum Q z l v → Within Q e o u v)
    (mk : am_mul Q e o m k x)
    (orig : BOTotal Q e o (BODiv Q e o F) n u)
    (hit : BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v)
    (sub : IntrinsicSum Q v z u) : BEBox Q e o x l n z := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hm := (bge_scan w ht nt base).1
  have hx := count_mul w hm hk mk
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨a,ha,sq⟩ := cd_mul w hn hn
  obtain ⟨b,hb,ra⟩ := cd_mul w hr ha
  obtain ⟨d,hd,cn⟩ := cd_mul w hc hn
  obtain ⟨g,_,td⟩ := cd_mul w ht hd
  obtain ⟨p,_,tb⟩ := cd_mul w ht hb
  obtain ⟨j,hj,ia⟩ := cd_mul w hi ha
  obtain ⟨q,_,tj⟩ := cd_mul w ht hj
  obtain ⟨J,pq⟩ := plus p q
  obtain ⟨h,scan⟩ := bo_exists w (bxd_data w ht) ho hn
  obtain ⟨s,cnt⟩ := bo_exists w (bxd_div_data w ht) ho hn
  obtain ⟨A,bh,_⟩ := am_total w (cd_axis w hb) h
  obtain ⟨B,gs,_⟩ := am_total w (cd_axis w (count_mul w ht hd td)) s
  have hb' := aq_comm w bh (am_star_axis w (whole_real w (bo_signed w (bxd_data w ht) scan)))
  have sg := aq_comm w gs (am_star_axis w (whole_real w (bo_signed w (bxd_div_data w ht) cnt)))
  obtain ⟨E,AB⟩ := plus A B
  obtain ⟨X₁,mE,_⟩ := am_total w (cd_axis w hm) E
  obtain ⟨Y₁,tJ,_⟩ := am_total w (cd_axis w ht) J
  have lim := bxd_upper w ht nt hn hc hb hi base scan cnt (save s cnt) sq cn td tb ia tj
    hb' sg AB pq mE tJ
  obtain ⟨r₁,hr₁,tk⟩ := cd_mul w ht hk
  obtain ⟨R,r₁z,_⟩ := am_total w (cd_axis w hr₁) z
  obtain ⟨U,V,hU,box,pU,VE⟩ := bxd_raw w data hn nn ht nt hk hr hc test tk sq ra cn td tb
    scan cnt hb' sg AB orig hit sub r₁z
  obtain ⟨Z,_,mU⟩ := cd_mul w hm hU
  obtain ⟨H,hH,tl⟩ := cd_mul w ht hl
  obtain ⟨S,_,Ha⟩ := cd_mul w hH ha
  have ZS := bxd_cut w ht hm hr hi hl ha ratio ra ia tb tj pq pU VE mE tJ lim mU tl Ha
  obtain ⟨L,_,tx⟩ := cd_mul w ht hx
  obtain ⟨Y,mR,_⟩ := am_total w (cd_axis w hm) R
  have out := bds_data w (bsp_rough_data w (ba_ones w) ht nt) data
  have hz := bpo_diff w (bo_signed w (bo_sum_data w (bo_repeat_data w data)) orig)
    (bo_signed w (bo_sum_data w out) hit) (an_swap w sub)
  exact be_reduce w ht nt hx hl hn hz tx tl
    ⟨Y,a,S,am_compose w (packet_commute w tk mk tx) r₁z mR,sq,Ha,
      be_extent w ZS (bq_box_mul w (be_self w hm) box mR mU)⟩

#print axioms bxd_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
