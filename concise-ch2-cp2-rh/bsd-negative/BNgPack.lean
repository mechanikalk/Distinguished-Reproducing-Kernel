import BMvReturn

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

/-- Add the same three weighted readings along one scan. The source
    can be signed. Only the ordering of each comparison is used. -/
theorem bng_pack_scan (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (mid : BOData Q e o H) (top : BOData Q e o I)
    (hl : rc_count Q e o l) (hb : rc_count Q e o b)
    (each : ∀ i x y u v, rc_count Q e o i → ¬ SameRow Q i o →
      F i x → G i y → H i u → I i v →
      ∃ a t g z, am_mul Q e o l y a ∧ am_mul Q e o b u t ∧
        IntrinsicSum Q a t g ∧ IntrinsicSum Q g v z ∧ Within Q e o x z)
    (hn : rc_count Q e o n)
    (first : BOScan Q e o F o n x) (second : BOScan Q e o G o n y)
    (third : BOScan Q e o H o n u) (last : BOScan Q e o I o n v) :
    ∃ a t g z, am_mul Q e o l y a ∧ am_mul Q e o b u t ∧
      IntrinsicSum Q a t g ∧ IntrinsicSum Q g v z ∧ Within Q e o x z := by
  have ho : rc_count Q e o o := rc_null am_refl
  have plus := (an_group w).reversible.toProbeSum.total
  refine rc_induct hn (fun j => ∀ x y u v, BOScan Q e o F o j x → BOScan Q e o G o j y →
    BOScan Q e o H o j u → BOScan Q e o I o j v →
    ∃ a t g z, am_mul Q e o l y a ∧ am_mul Q e o b u t ∧
      IntrinsicSum Q a t g ∧ IntrinsicSum Q g v z ∧ Within Q e o x z)
    ?_ ?_ x y u v first second third last
  · intro j jo x y u v sx sy su sv
    exact ⟨o,o,o,o,am_move w (am_zero_right w (cd_axis w hl)) am_refl
        (am_rev (bk_empty w jo sy)) am_refl,
      am_move w (am_zero_right w (cd_axis w hb)) am_refl (am_rev (bk_empty w jo su)) am_refl,
      (rc_add_zero w am_refl).mpr am_refl,(rc_add_zero w (bk_empty w jo sv)).mpr am_refl,
      o,ho,(rc_add_zero w am_refl).mpr (bk_empty w jo sx)⟩
  intro i j hi ih ij x y u v sx sy su sv
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨X₁,oldX⟩ := bo_exists w data ho hi
  obtain ⟨Y₁,oldY⟩ := bo_exists w out ho hi
  obtain ⟨U₁,oldU⟩ := bo_exists w mid ho hi
  obtain ⟨V₁,oldV⟩ := bo_exists w top ho hi
  obtain ⟨x₁,jx⟩ := data.1 j hj nj
  obtain ⟨y₁,jy⟩ := out.1 j hj nj
  obtain ⟨u₁,ju⟩ := mid.1 j hj nj
  obtain ⟨v₁,jv⟩ := top.1 j hj nj
  obtain ⟨a,t,g,z,oldA,oldT,oldG,oldZ,oldBound⟩ := ih X₁ Y₁ U₁ V₁ oldX oldY oldU oldV
  obtain ⟨a₁,t₁,g₁,z₁,newA,newT,newG,newZ,newBound⟩ := each j x₁ y₁ u₁ v₁ hj nj jx jy ju jv
  obtain ⟨A,ly,_⟩ := am_total w (cd_axis w hl) y
  obtain ⟨T,bu,_⟩ := am_total w (cd_axis w hb) u
  obtain ⟨W,gg⟩ := plus g g₁
  obtain ⟨Z,zz⟩ := plus z z₁
  have aa := ag_distrib w (bk_next w out hi ij oldY jy sy) oldA newA ly
  have tt := ag_distrib w (bk_next w mid hi ij oldU ju su) oldT newT bu
  exact ⟨A,T,W,Z,ly,bu,bp_grid w oldG newG gg aa tt,
    bp_grid w oldZ newZ zz gg (bk_next w top hi ij oldV jv sv),
    bds_harmonic_add w oldBound newBound (bk_next w data hi ij oldX jx sx) zz⟩

/-- Each of the three samplings has a separate injection into the
    original scan through d n. Their images may overlap. The number
    of copies is the sum of the given weights, including one at d. -/
theorem bng_pack (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (pos : ∀ i x, rc_count Q e o i → ¬ SameRow Q i o → G i x → rc_count Q e o x)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (pd : Within Q e o p d) (hl : rc_count Q e o l) (hb : rc_count Q e o b)
    (lb : IntrinsicSum Q l b r) (rs : IntrinsicSum Q r e s)
    (each : ∀ i j k x y u v, rc_count Q e o i → ¬ SameRow Q i o →
      am_mul Q e o p i j → am_mul Q e o d i k → F i x → G i y → G j u → G k v →
      ∃ a t g z, am_mul Q e o l y a ∧ am_mul Q e o b u t ∧
        IntrinsicSum Q a t g ∧ IntrinsicSum Q g v z ∧ Within Q e o x z)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (dn : am_mul Q e o d n m)
    (cost : BOTotal Q e o F n x) (total : BOTotal Q e o G m y)
    (sy : am_mul Q e o s y z) : Within Q e o x z := by
  have mid := bb_pass_data w out hp np
  have top := bb_pass_data w out hd nd
  have row : ∀ i x y u v, rc_count Q e o i → ¬ SameRow Q i o →
      F i x → G i y → (∃ j, am_mul Q e o p i j ∧ G j u) →
      (∃ k, am_mul Q e o d i k ∧ G k v) →
      ∃ a t g z, am_mul Q e o l y a ∧ am_mul Q e o b u t ∧
        IntrinsicSum Q a t g ∧ IntrinsicSum Q g v z ∧ Within Q e o x z := by
    rintro i x y u v hi ni ix iy ⟨j,pj,ju⟩ ⟨k,dk,kv⟩
    exact each i j k x y u v hi ni pj dk ix iy ju kv
  obtain ⟨q,hq,pn⟩ := cd_mul w hp hn
  have hm := count_mul w hd hn dn
  have qm := be_mono w hn pd (aq_comm w pn (cd_axis w hn)) (aq_comm w dn (cd_axis w hn))
  have nm := divisor_within w hn (aq_live w dn nd nn) ⟨d,hd,aq_comm w dn (cd_axis w hn)⟩
  obtain ⟨j,first⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  obtain ⟨k,second⟩ := (bo_sum_data w (bo_sum_data w mid)).1 n hn nn
  obtain ⟨u,third⟩ := (bo_sum_data w (bo_sum_data w top)).1 n hn nn
  obtain ⟨v,fourth⟩ := (bo_sum_data w (bo_sum_data w out)).1 q hq (aq_live w pn np nn)
  obtain ⟨a,t,g,h,lj,bk,at',gu,xh⟩ := bng_pack_scan w
    (bo_sum_data w data) (bo_sum_data w out) (bo_sum_data w mid) (bo_sum_data w top)
    hl hb (fun _ _ _ _ _ hi _ => bng_pack_scan w data out mid top hl hb row hi)
    hn cost first second third
  have scanPos : ∀ i x, rc_count Q e o i → ¬ SameRow Q i o →
      BOScan Q e o G o i x → rc_count Q e o x :=
    fun _ _ _ _ scan => (biv_seen w scan (fun _ _ hi ni _ => pos _ _ hi ni)).1
  have jy := (bsz_flat_mono w (bo_sum_data w out) scanPos hn hm nm first total).2
  have vy := (bsz_flat_mono w (bo_sum_data w out) scanPos hq hm qm fourth total).2
  have kv : Within Q e o k v := by
    refine bcl_double w mid out pos hp np ?_ pn second fourth
    rintro i j a t hi ni pi ⟨q,pq,qa⟩ jt
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (out.2.2 q j a t (count_mul w hp hi pq) (aq_live w pq np ni)
        (am_congr w pq pi am_refl am_refl) qa jt)⟩
  have uy : Within Q e o u y := by
    refine bcl_double w top out pos hd nd ?_ dn third total
    rintro i j a t hi ni di ⟨q,dq,qa⟩ jt
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (out.2.2 q j a t (count_mul w hd hi dq) (aq_live w dq nd ni)
        (am_congr w dq di am_refl am_refl) qa jt)⟩
  obtain ⟨A,ly,_⟩ := am_total w (cd_axis w hl) y
  obtain ⟨B,by',_⟩ := am_total w (cd_axis w hb) y
  obtain ⟨C,ry,_⟩ := am_total w (cd_axis w (count_add w hl hb lb)) y
  have gr := bds_harmonic_add w (be_mono w hl jy lj ly)
    (be_mono w hb (within_trans w kv vy) bk by') at' (ad_right w (an_group w) lb ly by' ry)
  exact within_trans w xh (bds_harmonic_add w gr uy gu
    (ad_right w (an_group w) rs ry am_one_left sy))

#print axioms bng_pack_scan
#print axioms bng_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
