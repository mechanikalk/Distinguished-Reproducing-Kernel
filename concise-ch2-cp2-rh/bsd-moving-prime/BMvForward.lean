import BMvMixed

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

/-- At magnification 4pk the original total costs p squares, the
    second shift costs at most 2p, and the first shift at most p.
    The second shift may still be reading the initial segment. -/
theorem bmv_fwd_cost (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hn : rc_count Q e o n)
    (hk : rc_count Q e o k) (two : IntrinsicSum Q e e d)
    (four : am_mul Q e o d d r) (rk : am_mul Q e o r k g)
    (pg : am_mul Q e o p g j) (pj : am_mul Q e o p j l)
    (box : Box Q e o a p) (ht : Whole Q e o t) (eq : BEEq Q e o p a x y z t)
    (orig : BEBox Q e o g e n x) (first : BEBox Q e o j e n y)
    (bp : Within Q e o b p) (bu : IntrinsicSum Q b e u)
    (second : BEBox Q e o l u n z) : BEBox Q e o k e n t := by
  have grp := an_group w
  have he := count_one w
  have hd := rc_succ he two
  have nd := ri_two_live w two
  have hr := count_mul w hd hd four
  have hj := count_mul w hp.1 (count_mul w hr hk rk) pg
  obtain ⟨m,hm,dp⟩ := cd_mul w hd hp.1
  obtain ⟨q,hq,rp⟩ := cd_mul w hr hp.1
  obtain ⟨h,mp⟩ := grp.reversible.toProbeSum.total m p
  have pp := ad_right w grp two am_one_left am_one_left dp
  have mm := ad_right w grp ((ri_double w two).mp four) dp dp rp
  have um := bds_harmonic_add w bp (be_pos w hp.1 hp.2.1) bu pp
  obtain ⟨v,c,s,pz,ay,xv,tc⟩ := eq
  have pe := am_one_right w (cd_axis w hp.1)
  have left := be_extend w hp.1 pg pe orig
  have right := be_more w hn um (be_factor w hj pj pz second)
  have mid := be_times w box ay pe first
  have sum := be_add w hj hp.1 hm left right xv (an_swap w mp)
  have total := be_diff w hj (count_add w hm hp.1 mp) hp.1 sum mid tc
    (defect_assoc w mp pp mm)
  exact be_reduce w hq (aq_live w rp (aq_live w four nd nd) hp.2.1) hk he hn ht
    (am_compose w (aq_comm w rp (cd_axis w hp.1)) rk pg)
    (am_one_right w (cd_axis w hq)) total

/-- Choose the cutoff before the prime, its trace and the filtered
    row. A single factor of the prime in the endpoint suffices. -/
theorem bmv_forward (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (thin : BOThin Q e o F) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ p a G n t, CountPrime Q e o p → Whole Q e o a →
      Box Q e o a p → BOData Q e o G → BEFilter Q e o p a F G →
      rc_count Q e o n → ¬ SameRow Q n o →
      (∀ c, am_mul Q e o p b c → Within Q e o c n) →
      BOTotal Q e o G n t → BEBox Q e o k e n t := by
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ he two
  have nd := ri_two_live w two
  obtain ⟨r,hr,four⟩ := cd_mul w hd hd
  obtain ⟨g,hg,rk⟩ := cd_mul w hr hk
  have old := (be_after w).mp thin g hg (aq_live w rk (aq_live w four nd nd) nk)
  obtain ⟨u,hu,both⟩ := bmv_mixed w data hg he old he
  obtain ⟨v,hv,tail⟩ := old
  obtain ⟨b,uv⟩ := plus u v
  have hb := count_add w hu hv uv
  refine ⟨b,hb,?_⟩
  intro p a G n t hp ha box out rel hn nn late total
  obtain ⟨c,_,pb⟩ := cd_mul w hp.1 hb
  have cn := late c pb
  have bn := within_trans w (be_mono w hb (be_pos w hp.1 hp.2.1)
    (am_one_right w (cd_axis w hb)) (aq_comm w pb (cd_axis w hb))) cn
  have first := bk_stride w data hp.1 hp.2.1
  have second := bk_stride w first hp.1 hp.2.1
  obtain ⟨x,read⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨y,once⟩ := (bo_sum_data w (bo_sum_data w first)).1 n hn nn
  obtain ⟨z,twice⟩ := (bo_sum_data w (bo_sum_data w second)).1 n hn nn
  obtain ⟨j,hj,pg⟩ := cd_mul w hp.1 hg
  obtain ⟨l,_,pj⟩ := cd_mul w hp.1 hj
  obtain ⟨by',m,s,h,_,em,sp,mh,bz⟩ := both p n j l y z hp hn nn pg pj
    (fun _ pu => within_trans w (be_mono w hp.1 ⟨v,hv,uv⟩ pu pb) cn) once twice
  have ms := be_mono w he (bo_inside w) (show am_mul Q e o e m m from am_one_left) em
  exact bmv_fwd_cost w hp hn hk two four rk pg pj box (bo_signed w (bo_sum_data w out) total)
    (be_total w data out hp.1 hp.2.1 ha rel hn nn read once twice total)
    (tail n x hn nn (within_trans w ⟨u,hu,an_swap w uv⟩ bn) read)
    by' (within_trans w ms sp) mh bz

#print axioms bmv_fwd_cost
#print axioms bmv_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
