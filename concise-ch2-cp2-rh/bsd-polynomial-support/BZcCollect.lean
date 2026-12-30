import BZcWalk
import BZcPrime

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- With no prime present the first sum is exactly one. -/
theorem bzc_unit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (te : SameRow Q t e)
    (hs : rc_count Q e o s) (hj : rc_count Q e o j) :
    BZcBand Q e o j s e (BFsKeep Q o (BFsInside Q e o t) F) := by
  have keep := bsz_keep w (ba_ones w) (ba_ones w)
  have start : BSzKeep Q e o (BAOnes Q e) (BAOnes Q e) e e :=
    .inl ⟨⟨o,⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,
      bo_start am_refl am_refl⟩,am_refl⟩,am_refl⟩
  have agree : BOAgree Q e o (BFsKeep Q o (BFsInside Q e o t) F)
      (BSzKeep Q e o (BAOnes Q e) (BAOnes Q e)) := by
    intro n x y hn nn nx ny
    rcases hs_row_cases w n e with ne|other
    · have inside : BFsInside Q e o t n := fun _ _ hit =>
        cd_move w hit am_refl (am_trans ne (am_rev te))
      have fx := (nx.resolve_right (fun no => no.1 inside)).2
      exact am_trans (data.2.2 n e x e hn nn ne fx one)
        (am_rev (keep.2.2 n e y e hn nn ne ny start))
    obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn other
    have outside : ¬ BFsInside Q e o t n := by
      intro support
      obtain ⟨_,hr,pr⟩ := cd_move w (support p hp pn) am_refl te
      exact hp.2.2.1 (factor_one w hp.1 hr pr).1
    have xo := (nx.resolve_left (fun yes => outside yes.1)).2
    have yo := (ny.resolve_left (fun yes => other (bsz_first w hn nn yes.1))).2
    exact am_trans xo (am_rev yo)
  intro n x hn nn obs
  have xe := bo_forward w keep agree obs (bex_unit_scan w (rc_null am_refl) hn nn)
  obtain ⟨v,nv,hv⟩ := bmo_pow w hn hs
  exact ⟨e,e,v,v,count_one w,bo_box w (am_rev xe) (be_self w (count_one w)),
    brv_unit w hj,nv,am_one_left,be_pos w hv (bmo_live w nn nv)⟩

/-- The same cost accounts for all powers of a prime once. Compare
    its d-th power to the multiplier before choosing an endpoint. -/
def BZcCost (Q : X → X → Prop) (e o j s d t : X) (G : X → X → Prop) : Prop :=
  ∃ c z, rc_count Q e o c ∧ rpow_at Q e o c d z ∧ Within Q e o z t ∧
    BZcBand Q e o j s c (BFsKeep Q o (BFsInside Q e o t) G)

theorem bzc_collect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) :
    ∃ j s, rc_count Q e o s ∧ IntrinsicSum Q s e j ∧
      ∀ d, rc_count Q e o d → ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
        (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r → ¬ CountDvd Q e o p g) ∧
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o → BSpAvoid Q e o r t →
          BZcCost Q e o j s d t G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,ee⟩ := plus e e
  obtain ⟨u,ve⟩ := plus v e
  have hu := rc_succ (rc_succ (count_one w) ee) ve
  obtain ⟨j,s,hs,sj,all⟩ := bzc_primes w hA hB mask nh hu
  obtain ⟨R',uj,_⟩ := bmo_pow w hu (rc_succ hs sj)
  obtain ⟨l,hl,restore⟩ := bzc_walk w hA hB mask path hs sj ee ve uj
  refine ⟨j,s,hs,sj,?_⟩
  intro d hd
  obtain ⟨L',lL,hL⟩ := bmo_pow w hl hd
  obtain ⟨m,hm,nm,covers⟩ := count_common_multiple w hL
  obtain ⟨r,hr,nr,ok⟩ := bv_join w (bv_keep hg ng) (bv_join w all (bv_keep hm nm))
  refine ⟨r,hr,nr,fun _ hp miss => (ok _ hp miss).1,?_⟩
  intro t ht nt
  refine count_prime_induction w ht nt
    (fun y => BSpAvoid Q e o r y → BZcCost Q e o j s d y G) ?_ ?_
  · intro a ae _
    exact ⟨e,e,count_one w,brv_unit w hd,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ae)⟩,
      bzc_unit w data unit ae hs (rc_succ hs sj)⟩
  intro p a b hp ha _ ih pa clean
  have hb := count_mul w hp.1 ha pa
  have pb : CountDvd Q e o p b := ⟨a,ha,pa⟩
  have miss := clean p hp pb
  obtain ⟨c,z,hc,cz,za,band⟩ := ih ((bsp_avoid_mul w hp ha pa miss).mp clean)
  have out := bfs_keep w data (bfs_inside w ha)
  rcases cd_decide w hp.1 ha with hit|fresh
  · have ab := be_mono w ha (be_pos w hp.1 hp.2.1) (am_one_right w (cd_axis w ha))
      (aq_comm w pa (cd_axis w ha))
    exact ⟨c,z,hc,cz,within_trans w za ab,bzc_move w out (bfs_dup w data hp ha pa hit) band⟩
  obtain ⟨_,⟨keep,safe⟩,large⟩ := ok p hp miss
  obtain ⟨δ,hδ,_,lδ⟩ := (bds_bound w (.inl hp.1) hL).resolve_right
    (fun low => large (covers p hp.1 hp.2.1 low))
  obtain ⟨x,px⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨y,hy,lc⟩ := cd_mul w hl hc
  obtain ⟨q,_,Lz⟩ := cd_mul w hL (bmo_count w hc cz)
  exact ⟨y,q,hy,(rpow_product w lc lL cz).mpr Lz,bmo_mul w hL ha ⟨δ,hδ,lδ⟩ za Lz pa,
    restore p x _ hp keep px (safe x px) (bfs_inside w hb) (bfs_stable w hp hb pb)
      c y hc lc (bzc_move w out (bfs_step w data hp ha pa fresh) band)⟩

#print axioms bzc_unit
#print axioms BZcCost
#print axioms bzc_collect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
