import BQrFirst
import BQrMarks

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

/-- A single span and set of marks reproduce each signed sum of the
    complementary weights throughout every sufficiently late square.
    Testing these sums recovers independence, even without asking
    that the individual weights agree. -/
theorem bqr_collect (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B i ↔
      ∃ C H b, rc_count Q e o b ∧
        ∀ r z n v, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          rc_count Q e o n → Within Q e o n z →
          BOScan Q e o (BLAt Q e o G
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BLWeight Q e o G)) n) o n v →
          BOScan Q e o (BLAt Q e o G
            (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r)
              (fun p a => ¬ CountDvd Q e o p h ∧
                ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                  CountRead Q e o (BVLeft Q e o A B p H) m a s)) n) o n v := by
  refine (bqr_marks w sol ee kc lc hA hB mask nh path).trans ?_
  constructor
  · rintro ⟨C,H,b,hb,all⟩
    refine ⟨C,H,b,hb,?_⟩
    intro r z n v hr br rr _ nz read
    refine bqr_scan w ?_ read
    rintro p x _ _ pn ⟨a,u,pa,pu,au⟩
    rcases pa with ⟨⟨hp,large⟩,wa⟩|miss
    · obtain ⟨ph,m,y,s,pp,order,left,ya⟩ :=
        all r z p a hr br rr hp large (within_trans w pn nz) wa
      exact ⟨y,u,.inl ⟨⟨hp,large⟩,ph,m,s,pp,order,left⟩,pu,am_move w au (am_rev ya) am_refl am_refl⟩
    exact ⟨a,u,.inr miss,pu,au⟩
  rintro ⟨C,H,b,hb,all⟩
  refine ⟨C,H,b,hb,?_⟩
  intro r z p x hr br rr hp large pz wx
  obtain ⟨a,ha,ap⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ra : Within Q e o r a := by
    obtain ⟨j,hj,rp|pr⟩ := rc_distance w hr hp.1
    · exact bqh_back w ap ⟨j,hj,rp⟩
        (fun eq => large ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
    exact (large ⟨j,hj,pr⟩).elim
  obtain ⟨s,_,aa⟩ := cd_mul w ha ha
  obtain ⟨c,_,rc⟩ := cd_mul w hr ha
  have zs := within_trans w (be_mono w hr ra rr rc)
    (be_mono w ha ra (aq_comm w rc (cd_axis w ha)) aa)
  have ps := within_trans w pz zs
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have weights := bl_data w data
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w ha
  obtain ⟨v,support⟩ := bo_exists w
    (bl_at_data w data (bfs_keep w weights (bqr_test w ht nt)) hp.1) (rc_null am_refl) hp.1
  have read := (bqr_weight w ha aa cover only ps).mp support
  have test := all a s p v ha (within_trans w br ra) aa hp.1 ps read
  obtain ⟨y,wy,yv⟩ := bqr_first w data one hp ap read
  obtain ⟨u,⟨ph,m,j,pp,order,left⟩,uv⟩ := bqr_first w data one hp ap test
  exact ⟨ph,m,u,j,pp,order,left,
    am_trans uv (am_trans (am_rev yv) (weights.2.2 p p y x hp.1 hp.2.1 am_refl wy wx))⟩

#print axioms bqr_collect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
