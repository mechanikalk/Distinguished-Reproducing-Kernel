import BSmRead
import BSmSample
import BSmUnscan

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

/-- A single cofactor row must serve both weights in every prefix.
    Reproducing the actual change then forces every entry of that row.
    No normalization of the trial row at the unit is needed. -/
theorem bsm_identify (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (other : BOData Q e o I) :
    (∃ b, rc_count Q e o b ∧
      ∀ r z n v x u, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
        rc_count Q e o n → Within Q e o n z →
        BOScan Q e o (BFsKeep Q o
          (fun d => ¬ (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)) (BKAt Q e o G n)) o n v →
        BOScan Q e o (BLAt Q e o I
          (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o (BODiv Q e o G))) n) o n x →
        BOScan Q e o (BLAt Q e o I
          (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n u →
        IntrinsicSum Q x v u) ↔ BOAgree Q e o (BODiv Q e o G) I := by
  have out := bo_repeat_data w data
  have ho : rc_count Q e o o := rc_null am_refl
  constructor
  · rintro ⟨b,hb,fit⟩ m x y hm nm mx my
    obtain ⟨r,z,p,n,hr,br,rr,hp,large,pm,nz⟩ := bsm_sample w hb hm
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
    refine am_trans xa (am_trans (bsm_twice w src dst (z:=z) ?_ n a c hn nn nz na nc) (am_rev yc))
    intro d l k hd dz left right
    obtain ⟨v,last⟩ := bo_exists w
      (bfs_keep w (bk_at_data w data hd) (bfs_neg (bsm_test w hr))) ho hd
    obtain ⟨s,first⟩ := bo_exists w (bl_at_data w other (bfs_keep w (bl_data w out) ok) hd) ho hd
    obtain ⟨u,final⟩ := bo_exists w (bl_at_data w other (bfs_keep w (bl_data w data) ok) hd) ho hd
    have after := (bqr_weight w hr rr cover only dz).mp first
    have before := (bqr_weight w hr rr cover only dz).mp final
    exact (bsm_read w data one other hr rr ht nt cover only hd dz left right last after before).mp
      (fit r z d v s u hr br rr hd dz last after before)
  intro same
  refine ⟨o,ho,?_⟩
  intro r z n v x u hr _ rr hn nz last after before
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have keep := bfs_keep w (ba_ones w) (bqr_test w ht nt)
  have src := bds_data w out keep
  have dst := bds_data w other keep
  obtain ⟨a,left⟩ := bo_exists w (bo_sum_data w src) ho hn
  obtain ⟨b,right⟩ := bo_exists w (bo_sum_data w dst) ho hn
  exact (bsm_read w data one other hr rr ht nt cover only hn nz left right last after before).mpr
    (bk_total_prefix w dst (fun d s t hd nd _ => bds_change w other keep same d s t hd nd) left right)

#print axioms bsm_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
