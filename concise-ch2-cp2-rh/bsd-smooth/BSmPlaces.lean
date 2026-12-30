import BSmRoom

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

/-- Keep the proposed span and the proposed marks fixed. The same
    pair is tested on every grid. A unit at the first spacing suffices
    for recovery, so we may use the next layer for all the cofactors. -/
theorem bsm_places (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (other : BOData Q e o I) (start : I e e) :
    BVPick Q e o A B i C H ↔
    ∃ b, rc_count Q e o b ∧
      ∀ r z n v, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
        rc_count Q e o n → Within Q e o n z →
        BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n v →
        BOScan Q e o (BLAt Q e o I
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (fun p a => ¬ CountDvd Q e o p h ∧
              ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                CountRead Q e o (BVLeft Q e o A B p H) m a s)) n) o n v := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have weights := bl_data w data
  have law := bl_reproduce w data one
  constructor
  · intro pick
    obtain ⟨b,hb,nb,all⟩ := bgd_all w sol ee kc lc hA hB mask nh path pick
    refine ⟨b,hb,?_⟩
    intro r z n v hr br rr hn nz orig
    refine bqr_scan w ?_ orig
    rintro p y _ _ pn ⟨x,u,px,pu,xu⟩
    rcases px with ⟨⟨hp,large⟩,wx⟩|miss
    · obtain ⟨t,_,_,cover,only⟩ := bqr_cover w hr
      have hit := (bqr_test_prime w cover only hp).mpr large
      obtain ⟨ph,T,m,a,s,l,ok,first,ret,order,read,jump,al⟩ :=
        all p hp (bqr_miss w hb nb br cover hp hit)
      obtain ⟨g,pg⟩ := data.1 p hp.1 hp.2.1
      have gl := (bgd_jump w data hp pg).mp jump
      have gx := bl_prime w data one weights law hp pg wx
      have ax := (an_group w).cancel
        ((ag_rows w (am_rev gl) am_refl am_refl).mp (an_swap w al)) gx am_refl
      exact ⟨a,u,.inl ⟨⟨hp,large⟩,ph,m,s,(rr_sign_square w sol ee ok first).mp ret,order,read⟩,
        pu,am_move w xu (am_rev ax) am_refl am_refl⟩
    exact ⟨x,u,.inr miss,pu,xu⟩
  rintro ⟨b,hb,all⟩
  obtain ⟨r,z,p,hr,br,rr,hp,rp,pz⟩ := bsm_room w hb
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  obtain ⟨v,support⟩ := bo_exists w
    (bl_at_data w other (bfs_keep w weights (bqr_test w ht nt)) hp.1) (rc_null am_refl) hp.1
  have fromG := (bqr_weight w hr rr cover only pz).mp support
  have marked := all r z p v hr br rr hp.1 pz fromG
  obtain ⟨x,wx,xv⟩ := bqr_first w other start hp rp fromG
  obtain ⟨a,⟨ph,m,s,pp,order,read⟩,av⟩ := bqr_first w other start hp rp marked
  obtain ⟨T,ok,first,_⟩ := bvi_view w sol ee hp.1 hp.2.1
  obtain ⟨u,gu⟩ := data.1 p hp.1 hp.2.1
  have ux := bl_prime w data one weights law hp gu wx
  have xa := am_trans xv (am_rev av)
  exact bgd_one w sol ee kc lc hA hB mask path hp ph
    ⟨T,m,a,s,u,ok,first,(rr_sign_square w sol ee ok first).mpr pp,order,read,
      (bgd_jump w data hp gu).mpr am_refl,
      (ag_rows w xa am_refl am_refl).mp (an_swap w ux)⟩

#print axioms bsm_places
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
