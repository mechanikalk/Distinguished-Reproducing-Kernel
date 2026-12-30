import BFrFilter
import BFrLate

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

/-- The two first sums along the strides use exactly the corresponding
    band on the unspaced row, with one and two factors of p saved. -/
theorem bfr_filter_tail_step (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hb : rc_count Q e o b) :
    ∃ a, rc_count Q e o a ∧ Within Q e o b a ∧
      ∀ n k m y z u v r s, rc_count Q e o k → BFrBand Q e o F b n k →
      rc_count Q e o m → Within Q e o a m → Within Q e o m n →
      BOScan Q e o (BSmSize Q e o (BKStride Q e o F p)) o m y →
      BOScan Q e o (BSmSize Q e o (BKStride Q e o (BKStride Q e o F p) p)) o m z →
      am_mul Q e o p y u → am_mul Q e o p z v → am_mul Q e o p v r →
      am_mul Q e o k m s → Within Q e o u s ∧ Within Q e o r s := by
  obtain ⟨a,ha,ba,pair⟩ := bfr_late_pair w hp np hb
  refine ⟨a,ha,ba,?_⟩
  intro n k m y z u v r s hk old hm am mn first second py' pz pv km
  obtain ⟨i,j,g,h,l,hi,hj,bi,bj,pi',gm,pj,ph,lm,iy,jz⟩ :=
    pair F src m y z hm am first second
  have ig := be_mono w hi (be_pos w hp np) (am_one_right w (cd_axis w hi))
    (aq_comm w pi' (cd_axis w hi))
  have jh := be_mono w hj (be_pos w hp np) (am_one_right w (cd_axis w hj))
    (aq_comm w pj (cd_axis w hj))
  have hh := count_mul w hp hj pj
  have hl := be_mono w hh (be_pos w hp np) (am_one_right w (cd_axis w hh))
    (aq_comm w ph (cd_axis w hh))
  obtain ⟨Y',hY,ki⟩ := cd_mul w hk hi
  obtain ⟨A',_,pY⟩ := cd_mul w hp hY
  obtain ⟨Z',hZ,kj⟩ := cd_mul w hk hj
  obtain ⟨B',hB,pZ⟩ := cd_mul w hp hZ
  obtain ⟨C',_,pB⟩ := cd_mul w hp hB
  have iy' := old i y Y' hi bi (within_trans w ig (within_trans w gm mn)) iy ki
  have jz' := old j z Z' hj bj (within_trans w jh
    (within_trans w hl (within_trans w lm mn))) jz kj
  exact ⟨within_trans w (be_mono w hp iy' py' pY) (be_mono w hk gm (packet_commute w pi' ki pY) km),
    within_trans w (be_mono w hp (be_mono w hp jz' pz pZ) pv pB)
      (be_mono w hk lm (packet_commute w ph (packet_commute w pj kj pZ) pB) km)⟩

/-- A band for the input gives a band with triple the cap for the
    output. Neither endpoint used to recover the strides is omitted. -/
theorem bfr_filter_tail_forward (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e q)
    (box : Box Q e o a p) (rel : BEFilter Q e o p a F G) : BFrTail Q e o F G := by
  have hq := rc_succ (count_one w) two
  obtain ⟨c,qe⟩ := (an_group w).reversible.toProbeSum.total q e
  refine ⟨c,rc_succ hq qe,roc_live w hq qe,?_⟩
  intro b hb
  obtain ⟨j,hj,bj,pair⟩ := bfr_filter_tail_step w src hp.1 hp.2.1 hb
  refine ⟨j,hj,?_⟩
  intro n k l _ hk _ ck band m t v hm jm mn read lm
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
  obtain ⟨u,r',r,s,pz,py',ab,rx,ts⟩ := bfr_filter_scan w dst second one src
    hp.1 hp.1 (be_self w hp.1) box flip hm read mz my mx
  obtain ⟨g,hg,km⟩ := cd_mul w hk hm
  have hz := (biv_seen w mz (fun _ _ _ _ _ hit => hit.1)).1
  have hu := count_mul w hp.1 hz pz
  obtain ⟨i,_,pu⟩ := cd_mul w hp.1 hu
  obtain ⟨bg,ig⟩ := pair n k m y z r' u i g hk band hm jm mn my mz py' pz pu km
  have ug := within_trans w (be_mono w hu (be_pos w hp.1 hp.2.1)
    (am_one_right w (cd_axis w hu)) (aq_comm w pu (cd_axis w hu))) ig
  obtain ⟨h,_,qg⟩ := cd_mul w hq hg
  have rg := bds_harmonic_add w ug bg ab (ad_right w (an_group w) two am_one_left am_one_left qg)
  exact within_trans w ts (bds_harmonic_add w rg (band m x g hm (within_trans w bj jm) mn mx km) rx
    (ad_right w (an_group w) qe qg am_one_left (bhc_assoc w ck km lm)))

#print axioms bfr_filter_tail_step
#print axioms bfr_filter_tail_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
