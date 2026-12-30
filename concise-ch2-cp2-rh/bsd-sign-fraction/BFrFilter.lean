import BFrFilterStep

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

/-- The original filter costs at most three copies of the input cap.
    Each stride saves a factor p before applying its coefficient. -/
theorem bfr_filter_forward (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e q)
    (box : Box Q e o a p) (rel : BEFilter Q e o p a F G) : BFrControl Q e o F G := by
  have hq := rc_succ (count_one w) two
  obtain ⟨c,qe⟩ := (an_group w).reversible.toProbeSum.total q e
  refine ⟨c,rc_succ hq qe,roc_live w hq qe,?_⟩
  intro n k l _ hk _ ck cap m t v hm mn read lm
  rcases hs_row_cases w m o with mo|nm
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w mo read) (am_rev ((am_zero w lm).mpr (.inr mo))))⟩
  have one := bk_stride w src hp.1 hp.2.1
  have second := bk_stride w one hp.1 hp.2.1
  obtain ⟨x,mx⟩ := bo_exists w (bmag_size_data w src) (rc_null am_refl) hm
  obtain ⟨y,my⟩ := bo_exists w (bmag_size_data w one) (rc_null am_refl) hm
  obtain ⟨z,mz⟩ := bo_exists w (bmag_size_data w second) (rc_null am_refl) hm
  have flip : ∀ i t z y x, rc_count Q e o i → ¬ SameRow Q i o →
      G i t → BKStride Q e o (BKStride Q e o F p) p i z →
      BKStride Q e o F p i y → F i x → BEEq Q e o a p t z y x := by
    intro i t z y x hi ni it iz iy ix
    obtain ⟨b,c,r,pz,ay,xb,tc⟩ := rel i x y z t hi ni ix iy iz it
    exact ⟨c,b,r,ay,pz,tc,xb⟩
  obtain ⟨a,b,r,s,pz,py',ab,rx,ts⟩ := bfr_filter_scan w dst second one src
    hp.1 hp.1 (be_self w hp.1) box flip hm read mz my mx
  obtain ⟨g,hg,km⟩ := cd_mul w hk hm
  have hz := (biv_seen w mz (fun _ _ _ _ _ hit => hit.1)).1
  have ha := count_mul w hp.1 hz pz
  obtain ⟨j,_,pa⟩ := cd_mul w hp.1 ha
  have old : ∀ i x y, rc_count Q e o i → Smaller Q e o i m →
      BOScan Q e o (BSmSize Q e o F) o i x → am_mul Q e o k i y → Within Q e o x y := by
    rintro i x y hi ⟨d,hd,_,id'⟩
    exact cap i x y hi (within_trans w ⟨d,hd,id'⟩ mn)
  obtain ⟨bg,jg⟩ := bfr_filter_step w src hp.1 hp.2.1 hp.2.2.1 hm nm hk old my mz py' pz pa km
  have ag := within_trans w (be_mono w ha (be_pos w hp.1 hp.2.1)
    (am_one_right w (cd_axis w ha)) (aq_comm w pa (cd_axis w ha))) jg
  obtain ⟨h,_,qg⟩ := cd_mul w hq hg
  have rg := bds_harmonic_add w ag bg ab (ad_right w (an_group w) two am_one_left am_one_left qg)
  exact within_trans w ts (bds_harmonic_add w rg (cap m x g hm mn mx km) rx
    (ad_right w (an_group w) qe qg am_one_left (bhc_assoc w ck km lm)))

/-- If the trace is bounded by p−2, the two earlier scans together
    cost at most p−1 copies of the output cap. Its last copy pays
    for the output itself, giving an input cap p times as large. -/
theorem bfr_filter_reverse (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (hd : rc_count Q e o d) (two : IntrinsicSum Q e e q) (dq : IntrinsicSum Q d q p)
    (box : Box Q e o a d) (rel : BEFilter Q e o p a F G) : BFrControl Q e o G F := by
  have one := bk_stride w src hp np
  have second := bk_stride w one hp np
  obtain ⟨b,de⟩ := (an_group w).reversible.toProbeSum.total d e
  have hb := rc_succ hd de
  have be' := defect_assoc w de two dq
  refine ⟨p,hp,np,?_⟩
  intro n k l _ hk _ pk cap m x v hm mn read lm
  have hl := count_mul w hp hk pk
  refine row_count_descent w (fun i => Within Q e o i n →
    ∀ x v, BOScan Q e o (BSmSize Q e o F) o i x →
      am_mul Q e o l i v → Within Q e o x v) ?_ hm mn x v read lm
  intro j hj ih jn x v first lj
  rcases hs_row_cases w j o with jo|nj
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w jo first) (am_rev ((am_zero w lj).mpr (.inr jo))))⟩
  have old : ∀ i x y, rc_count Q e o i → Smaller Q e o i j →
      BOScan Q e o (BSmSize Q e o F) o i x → am_mul Q e o l i y → Within Q e o x y := by
    rintro i x y hi ⟨s,hs,ns,is'⟩
    exact ih i hi ⟨s,hs,ns,is'⟩ (within_trans w ⟨s,hs,is'⟩ jn) x y
  obtain ⟨y,jy⟩ := bo_exists w (bmag_size_data w one) (rc_null am_refl) hj
  obtain ⟨z,jz⟩ := bo_exists w (bmag_size_data w second) (rc_null am_refl) hj
  obtain ⟨t,jt⟩ := bo_exists w (bmag_size_data w dst) (rc_null am_refl) hj
  obtain ⟨u,c,r,s,dy,pz,uc,rt,xs⟩ :=
    bfr_filter_scan w src one second dst hd hp box (be_self w hp) rel hj first jy jz jt
  have hy := (biv_seen w jy (fun _ _ _ _ _ hit => hit.1)).1
  have hz := (biv_seen w jz (fun _ _ _ _ _ hit => hit.1)).1
  have hc := count_mul w hp hz pz
  obtain ⟨Y',_,py'⟩ := cd_mul w hp hy
  obtain ⟨C',_,pc⟩ := cd_mul w hp hc
  obtain ⟨g,hg,kj⟩ := cd_mul w hk hj
  have pg := bhc_assoc w pk kj lj
  obtain ⟨yv,cv⟩ := bfr_filter_step w src hp np ne hj nj hl old jy jz py' pz pc lj
  have yg := be_order w hp np hy hg py' pg yv
  have cg := be_order w hp np hc hg pc pg cv
  obtain ⟨D',_,dg⟩ := cd_mul w hd hg
  obtain ⟨B',_,bg⟩ := cd_mul w hb hg
  have rg := bds_harmonic_add w (be_mono w hd yg dy dg) cg uc
    (ad_right w (an_group w) de dg am_one_left bg)
  exact within_trans w xs (bds_harmonic_add w rg (cap j t g hj jn jt kj) rt
    (ad_right w (an_group w) be' bg am_one_left pg))

/-- Compose with the opposite displacement before estimating the
    inverse. At p² the new displacement is bounded by p²−2. -/
theorem bfr_filter (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (hp : CountPrime Q e o p) (ne : ¬ SameRow Q p q) (two : IntrinsicSum Q e e q)
    (_ha : Whole Q e o a) (box : Box Q e o a p) (rel : BEFilter Q e o p a F G) :
    BFrControl Q e o G F := by
  obtain ⟨m,c,d,u,H,pp,hd,dq,bound,au,mid,first,second⟩ :=
    be_trace w src dst hp two ne box rel
  have me : ¬ SameRow Q m e := fun eq => hp.2.2.1
    (factor_one w hp.1 hp.1 (am_move w pp am_refl am_refl eq)).1
  exact bfr_trans w (bfr_filter_forward w dst mid hp two (be_neg w au box) first)
    (bfr_filter_reverse w src mid (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
      me hd two dq bound second)

#print axioms bfr_filter_forward
#print axioms bfr_filter_reverse
#print axioms bfr_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
