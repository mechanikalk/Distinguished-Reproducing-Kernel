import BYhHit
import BYbRound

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A common start and end for both bounds. The interval includes
    both endpoints and the tests cover every reading of each sum. -/
def BYhWindow (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m b l, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b → rc_count Q e o l →
    ∃ n r, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧ IntrinsicSum Q n l r ∧
      ∀ x u v s y, rc_count Q e o x → Within Q e o n x → Within Q e o x r →
        BOTotal Q e o G x u → BOTotal Q e o (BSmSize Q e o G) x v →
        am_mul Q e o x x s → am_mul Q e o m u y → Box Q e o y v ∧ Box Q e o y s

/-- Fix the bound z at the endpoint x. At magnification (l+1)m
    the first total and each of the at most l increments fit within z.
    Adding them and cancelling l+1 gives the desired bound at m. -/
theorem byh_window_bound (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (hl : rc_count Q e o l)
    (la : IntrinsicSum Q l e a) (ap : am_mul Q e o a m p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nr : IntrinsicSum Q n l r)
    (_hx : rc_count Q e o x) (nx : Within Q e o n x) (xr : Within Q e o x r)
    (total : BOTotal Q e o G x u) (mu : am_mul Q e o m u y)
    (first : BOTotal Q e o G n v) (pv : am_mul Q e o p v t)
    (hz : rc_count Q e o z) (hit : Box Q e o t z)
    (inc : ∀ i b c, rc_count Q e o i → ¬ SameRow Q i o →
      Within Q e o n i → Within Q e o i x → BOScan Q e o G o i b →
      am_mul Q e o p b c → Box Q e o c z) : Box Q e o y z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rows := bo_sum_data w data
  have ha := rc_succ hl la
  have hp := count_mul w ha hm ap
  obtain ⟨d,hd,nd⟩ := nx
  have walk : ∀ i V Y j s, IntrinsicSum Q n d i → Within Q e o i x →
      BOTotal Q e o G i V → am_mul Q e o p V Y → IntrinsicSum Q d e j →
      am_mul Q e o j z s → Box Q e o Y s := by
    refine rc_induct hd (fun k => ∀ i V Y j s, IntrinsicSum Q n k i → Within Q e o i x →
      BOTotal Q e o G i V → am_mul Q e o p V Y → IntrinsicSum Q k e j →
      am_mul Q e o j z s → Box Q e o Y s) ?_ ?_
    · intro k ko i V Y j s nk _ read pV kj jz
      have same := (bo_sum_data w rows).2.2 n i v V hn nn ((rc_add_zero w ko).mp nk) first read
      have zs := am_congr w am_one_left jz ((rc_add_zero w ko).mp (an_swap w kj)) am_refl
      exact bo_box w (am_congr w pv pV am_refl same)
        (be_extent w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr zs⟩ hit)
    intro k q hk ih kq i V Y j s nq ix read pV qj jz
    obtain ⟨g,nk⟩ := plus n k
    have hg := count_add w hn hk nk
    have gi := defect_assoc w nk kq nq
    have hi := rc_succ hg gi
    obtain ⟨A,old⟩ := bo_exists w rows (rc_null am_refl) hg
    obtain ⟨U,pA,_⟩ := am_total w (cd_axis w hp) A
    obtain ⟨B,step⟩ := bo_exists w data (rc_null am_refl) hi
    obtain ⟨W,pB,_⟩ := am_total w (cd_axis w hp) B
    obtain ⟨R,_,qz⟩ := cd_mul w (rc_succ hk kq) hz
    have prev := ih g A U q R nk (within_trans w ⟨e,count_one w,gi⟩ ix) old pA kq qz
    have add := inc i B W hi (roc_live w hg gi) ⟨q,rc_succ hk kq,nq⟩ ix step pB
    exact be_plus w prev add (ag_distrib w (bk_next w rows hg gi old step read) pA pB pV)
      (ad_right w grp qj qz am_one_left jz)
  obtain ⟨j,dj⟩ := plus d e
  obtain ⟨s,_,jz⟩ := cd_mul w (rc_succ hd dj) hz
  obtain ⟨S,_,az⟩ := cd_mul w ha hz
  obtain ⟨T,pu,_⟩ := am_total w (cd_axis w hp) u
  have dl := be_skip w (an_swap w nd) (an_swap w nr) xr
  have ja := bds_harmonic_add w dl (bo_inside w) dj la
  have sS := be_mono w hz ja (aq_comm w jz (cd_axis w hz)) (aq_comm w az (cd_axis w hz))
  exact be_drop w ha (roc_live w hl la) hz (whole_mul w (.inl hm) (bo_signed w rows total) mu)
    (bhc_assoc w ap mu pu) az (be_extent w sS (walk x u T j s nd (bo_inside w) total pu dj jz))

/-- Choose a single start after both increment estimates take effect.
    The square and the double total of magnitudes both increase weakly. -/
theorem byh_window (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (find : ∀ m b, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b →
      BYhHit Q e o G m b) : BYhWindow Q e o G := by
  intro m b l hm nm hb hl
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have costs := bo_sum_data w (bmag_size_data w data)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,la⟩ := plus l e
  obtain ⟨p,hp,ap⟩ := cd_mul w (rc_succ hl la) hm
  have np := aq_live w ap (roc_live w hl la) nm
  obtain ⟨c,hc,square⟩ := bcv_first w hA hB mask nh path p hp np
  obtain ⟨d,hd,mass⟩ := byb_sign_jump w hA hB mask nh path hp
  obtain ⟨k,hk,both⟩ := bb_middle_after w hc hd
  obtain ⟨q,hq,after⟩ := bb_middle_after w hb hk
  obtain ⟨n,V,Z,S,T,hn,nn,qn,first,cost,sq,pV,relative,small⟩ := find p q hp np hq
  obtain ⟨bn,kn,_⟩ := after n qn
  obtain ⟨cn,dn,_⟩ := both n kn
  obtain ⟨r,nr⟩ := plus n l
  refine ⟨n,r,hn,nn,bn,nr,?_⟩
  intro x u v s y hx nx xr total price xx mu
  constructor
  · refine byh_window_bound w data hm hl la ap hn nn nr hx nx xr total mu first pV
      (byb_sign_count w price) (be_extent w (byb_mono w data hn hx nx cost price) relative) ?_
    intro j U Y hj _ nj jx scan pU
    obtain ⟨z,read⟩ := bo_exists w costs (rc_null am_refl) hj
    exact be_extent w (byb_mono w data hj hx jx read price)
      (mass j U z p Y hj (within_trans w dn nj) scan read (be_self w hp) pU)
  refine byh_window_bound w data hm hl la ap hn nn nr hx nx xr total mu first pV
    (count_mul w hx hx xx) (be_extent w (be_both w hn hx nx sq xx) small) ?_
  intro j U Y hj nj atJ jx scan pU
  obtain ⟨z,_,jj⟩ := cd_mul w hj hj
  exact be_extent w (be_both w hj hx jx jj xx)
    (square j U Y z hj nj (within_trans w cn atJ) scan pU jj)

#print axioms BYhWindow
#print axioms byh_window_bound
#print axioms byh_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
