import BYjSparse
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

/-- A cutoff read from the actual prime count at this endpoint.
    It accounts for all large prime factors of the spacings. -/
def BYjCut (Q : X → X → Prop) (e o k m n r : X) : Prop :=
  rc_count Q e o r ∧ ¬ SameRow Q r o ∧
  ∃ z j a d g, am_mul Q e o r r z ∧ Within Q e o n z ∧ am_mul Q e o m k j ∧
    BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n a ∧
    am_mul Q e o j a d ∧ am_mul Q e o n d g ∧ Within Q e o g z

/-- If n ≤ ar then every d with a² d ≤ n satisfies n d ≤ r². -/
theorem byj_fit (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hr : rc_count Q e o r) (hn : rc_count Q e o n) (hd : rc_count Q e o d)
    (ar : am_mul Q e o a r y) (ny : Within Q e o n y)
    (aa : am_mul Q e o a a t) (td : am_mul Q e o t d v) (vn : Within Q e o v n)
    (nd : am_mul Q e o n d g) (rr : am_mul Q e o r r z) : Within Q e o g z := by
  have ht := count_mul w ha ha aa
  have hy := count_mul w ha hr ar
  obtain ⟨l,_,tg⟩ := cd_mul w ht (count_mul w hn hd nd)
  obtain ⟨b,_,nn⟩ := cd_mul w hn hn
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  exact be_order w ht (aq_live w aa na na) (count_mul w hn hd nd) (count_mul w hr hr rr)
    tg (aq_quad w ar ar aa rr yy) (within_trans w
      (be_mono w hn vn (packet_commute w td nd tg) nn) (be_both w hn hy ny nn yy))

/-- Every requested quotient is eventually reached. No fixed
    fraction of the endpoint has to remain in the smaller scan. -/
theorem byj_choose (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hm : rc_count Q e o m)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) :
    ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → Within Q e o b n →
      ∃ r u, BYjCut Q e o k m n r ∧ Within Q e o l r ∧ am_mul Q e o l r u ∧ Within Q e o u n := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ll⟩ := plus l l
  have ha := count_add w hl hl ll
  have na := (ro_rise w (roc_nonnegative w hl) ⟨roc_nonnegative w hl,nl⟩ ll).2
  obtain ⟨t,ht,aa⟩ := cd_mul w ha ha
  obtain ⟨j,hj,mk⟩ := cd_mul w hm hk
  obtain ⟨q,hq,tj⟩ := cd_mul w ht hj
  obtain ⟨c,hc,save⟩ := byj_sparse w hq
  obtain ⟨b,hb,late⟩ := bb_middle_after w hc ht
  refine ⟨b,hb,?_⟩
  intro n hn bn
  obtain ⟨cn,tn,_⟩ := late n bn
  obtain ⟨x',_,sq⟩ := cd_mul w hl hl
  have ln := within_trans w (be_both w hl ha ⟨l,hl,ll⟩ sq aa) tn
  obtain ⟨i,ni⟩ := plus n e
  obtain ⟨r,u,_,y,hr,lr',lr,_,_,un,uu,iy⟩ := byb_round w hl nl hl nl sq hn ln ni
  have er := within_trans w (be_pos w hl nl) lr'
  have nr : ¬ SameRow Q r o := fun ro => (am_one_live w) (am_trans (count_bound_antisymm w er
    ⟨e,count_one w,an_swap w ((rc_add_zero w ro).mpr am_refl)⟩) ro)
  obtain ⟨_,_,prod⟩ := cd_mul w ha hr
  have ar := am_move w prod am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) ll lr lr prod) uu)
  have ny := within_trans w ⟨e,count_one w,ni⟩ iy
  obtain ⟨z,_,rr⟩ := cd_mul w hr hr
  have nz := byj_fit w ha na hr hn (count_one w) ar ny aa
    (am_one_right w (cd_axis w ht)) tn (am_one_right w (cd_axis w hn)) rr
  obtain ⟨x,scan⟩ := bo_exists w (bfs_keep w (ba_ones w) (bpg_prime w)) (rc_null am_refl) hn
  have hx : rc_count Q e o x := by
    refine bsz_div_scan w ?_ scan
    rintro _ _ _ _ (⟨_,eq⟩|⟨_,eq⟩)
    · exact count_move w (count_one w) (am_rev eq)
    exact rc_null eq
  obtain ⟨d,hd,jx⟩ := cd_mul w hj hx
  obtain ⟨v,_,td⟩ := cd_mul w ht hd
  obtain ⟨g,_,ng⟩ := cd_mul w hn hd
  have vn := save n x v hn cn scan (am_compose w tj jx td)
  exact ⟨r,u,⟨hr,nr,z,j,x,d,g,rr,nz,mk,scan,jx,ng,
    byj_fit w ha na hr hn hd ar ny aa td vn ng rr⟩,lr',lr,un⟩

#print axioms BYjCut
#print axioms byj_fit
#print axioms byj_choose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
