import BRmSample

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

/-- Restrict the comparison to prefixes where the full sum of the
    prime group magnitudes passes a fixed magnification. Even this
    determines every entry of the common cofactor row. -/
theorem brm_detect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (other : BOData Q e o I) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    (∃ b, rc_count Q e o b ∧
      ∀ r z n v x u, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
        rc_count Q e o n → Within Q e o n z →
        Within Q e o b n →
        (∃ g l s, BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G)
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n g ∧
          am_mul Q e o k g l ∧ am_mul Q e o n n s ∧ Box Q e o l s) →
        BOScan Q e o (BFsKeep Q o
          (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v →
        BOScan Q e o (BLAt Q e o I
          (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x →
        BOScan Q e o (BLAt Q e o I
          (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n u →
        IntrinsicSum Q x v u) ↔ BOAgree Q e o (BODiv Q e o G) I := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have out := bo_repeat_data w data
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  constructor
  · rintro ⟨b,hb,fit⟩ m x y hm nm mx my
    obtain ⟨f',mf⟩ := (an_group w).reversible.toProbeSum.total m e
    obtain ⟨B',hB',late⟩ := brm_short w hA hB mask (bo_more path ij)
      f' (rc_succ hm mf) k hk nk
    obtain ⟨b',hb',both⟩ := bb_middle_after w hb hB'
    obtain ⟨r,z,p,n,V,hr,br',rr,hp,large,pm,nz,rf,nV⟩ := brm_sample w hb' hm mf
    obtain ⟨br,Br,_⟩ := both r br'
    obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
    have pt : ¬ CountDvd Q e o p t := fun hit => large (only p hp hit)
    have hn := count_mul w hp.1 hm pm
    have nn := aq_live w pm hp.2.1 nm
    have ok := bqr_test w ht nt
    have keep := bfs_keep w (ba_ones w) ok
    have src := bds_data w out keep
    have dst := bds_data w other keep
    obtain ⟨a,na⟩ := src.1 n hn nn
    obtain ⟨c,nc⟩ := dst.1 n hn nn
    have xa := bsm_at w out hr rr ht nt cover hp pt hm nm pm nz mx na
    have yc := bsm_at w other hr rr ht nt cover hp pt hm nm pm nz my nc
    refine am_trans xa (am_trans (bsm_twice w src dst (z:=n) ?_ n a c hn nn
      ⟨o,ho,(rc_add_zero w am_refl).mpr am_refl⟩ na nc) (am_rev yc))
    intro d l i' hd dn left right
    have dz := within_trans w dn nz
    obtain ⟨D',hD,dr|rd⟩ := rc_distance w hd hr
    · have dl : Within Q e o d r := ⟨D',hD,dr⟩
      have first := (bqr_weight w hr rr cover only dz).mp (bds_fold w out keep hd left)
      have last := (bqr_weight w hr rr cover only dz).mp (bds_fold w other keep hd right)
      exact am_trans (brm_blank w dl first) (am_rev (brm_blank w dl last))
    have rd' : Within Q e o r d := ⟨D',hD,rd⟩
    have bd := within_trans w br rd'
    obtain ⟨_,g,_,mag,_⟩ := bsm_packet w data hr rr hd dz
    obtain ⟨L,kg,_⟩ := am_total w (cd_axis w hk) g
    obtain ⟨S,_,dd⟩ := cd_mul w hd hd
    have good := late r z V d g L S hr Br rr rf hd (within_trans w Br rd') dz
      (within_trans w dn nV) mag kg dd
    obtain ⟨v,last⟩ := bo_exists w
      (bfs_keep w (bk_at_data w data hd) (bfs_neg (bsm_test w hr))) ho hd
    obtain ⟨s,first⟩ := bo_exists w (bl_at_data w other (bfs_keep w (bl_data w out) ok) hd) ho hd
    obtain ⟨u,final⟩ := bo_exists w (bl_at_data w other (bfs_keep w (bl_data w data) ok) hd) ho hd
    have after := (bqr_weight w hr rr cover only dz).mp first
    have before := (bqr_weight w hr rr cover only dz).mp final
    exact (bsm_read w data one other hr rr ht nt cover only hd dz left right last after before).mp
      (fit r z d v s u hr br rr hd dz bd ⟨g,L,S,mag,kg,dd,good⟩ last after before)
  intro same
  obtain ⟨b,hb,all⟩ := (bsm_identify w data one other).mpr same
  exact ⟨b,hb,fun r z n v x u hr br rr hn nz _ _ => all r z n v x u hr br rr hn nz⟩

#print axioms brm_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
