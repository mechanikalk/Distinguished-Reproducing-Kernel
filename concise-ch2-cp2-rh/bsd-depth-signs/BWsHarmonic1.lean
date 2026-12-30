import BMdReturn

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

/-- A block of j terms after b has cleared sum t with bt ≤ jl.
    Every term, multiplied by its own index, is exactly l. -/
theorem bws_harmonic_block (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hb : rc_count Q e o b) (hl : rc_count Q e o l)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l)
    (old : BOScan Q e o F o b u) (hj : rc_count Q e o j)
    (bj : IntrinsicSum Q b j m) (lim : Within Q e o m n) (scan : BOScan Q e o F o m v) :
    ∃ t p q, rc_count Q e o t ∧ IntrinsicSum Q u t v ∧
      am_mul Q e o b t p ∧ am_mul Q e o j l q ∧ Within Q e o p q := by
  refine rc_induct hj (fun j => ∀ m v, IntrinsicSum Q b j m → Within Q e o m n →
    BOScan Q e o F o m v → ∃ t p q, rc_count Q e o t ∧ IntrinsicSum Q u t v ∧
      am_mul Q e o b t p ∧ am_mul Q e o j l q ∧ Within Q e o p q) ?_ ?_ m v bj lim scan
  · intro j jo m v bm _ read
    have uv := bo_prefix w am_refl (fun a d x y ha na _ => data.2.2 a d x y ha na)
      old read ((rc_add_zero w jo).mp bm)
    exact ⟨o,o,o,rc_null am_refl,(rc_add_zero w am_refl).mpr uv,
      am_zero_right w (cd_axis w hb),am_move w am_zero_left (am_rev jo) am_refl am_refl,
      bo_inside w⟩
  intro i j hi ih ij m v bm lim read
  obtain ⟨a,bi⟩ := (an_group w).reversible.toProbeSum.total b i
  have ha := count_add w hb hi bi
  have am := defect_assoc w bi ij bm
  have hm := rc_succ ha am
  have nm := roc_live w ha am
  obtain ⟨r,prev⟩ := bo_exists w data (rc_null am_refl) ha
  obtain ⟨t,p,q,ht,ut,bt,il,pq⟩ :=
    ih a r bi (within_trans w ⟨e,count_one w,am⟩ lim) prev
  obtain ⟨y,my⟩ := data.1 m hm nm
  obtain ⟨hy,mul⟩ := rule m y hm nm lim my
  obtain ⟨s,_,by'⟩ := cd_mul w hb hy
  have hj := rc_succ hi ij
  have sl := be_mono w hy ⟨j,hj,bm⟩ (aq_comm w by' (cd_axis w hy))
    (aq_comm w mul (cd_axis w hy))
  obtain ⟨z,ty⟩ := (an_group w).reversible.toProbeSum.total t y
  have hz := count_add w ht hy ty
  obtain ⟨c,_,bz⟩ := cd_mul w hb hz
  obtain ⟨d,_,jl⟩ := cd_mul w hj hl
  exact ⟨z,c,d,hz,az_rotate w ut ty (bk_next w data ha am prev my read),bz,jl,
    bds_harmonic_add w pq sl (ag_distrib w ty bt by' bz)
      (ad_right w (an_group w) ij il am_one_left jl)⟩

/-- At b = kx the next x terms together cost at most the single
    term returned at k. Every such term fits under the clearing. -/
theorem bws_harmonic_next (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hl : rc_count Q e o l)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (kx : am_mul Q e o k x b) (bx : IntrinsicSum Q b x m)
    (lim : Within Q e o m n) (old : BOScan Q e o F o b u) (scan : BOScan Q e o F o m v)
    (ky : F k y) :
    ∃ t, IntrinsicSum Q u t v ∧ Within Q e o t y ∧ Within Q e o y l := by
  have hb := count_mul w hk hx kx
  have nb := aq_live w kx nk nx
  have kn := within_trans w (divisor_within w hk nb ⟨x,hx,kx⟩)
    (within_trans w ⟨x,hx,bx⟩ lim)
  obtain ⟨hy,mul⟩ := rule k y hk nk kn ky
  obtain ⟨t,p,q,ht,ut,bt,xl,pq⟩ := bws_harmonic_block w data hb hl rule old hx bx lim scan
  have by' := am_compose w (aq_comm w kx (cd_axis w hx)) mul xl
  exact ⟨t,ut,be_order w hb nb ht hy bt by' pq,
    be_mono w hy (be_pos w hk nk) (am_one_right w (cd_axis w hy))
      (aq_comm w mul (cd_axis w hy))⟩

#print axioms bws_harmonic_block
#print axioms bws_harmonic_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
