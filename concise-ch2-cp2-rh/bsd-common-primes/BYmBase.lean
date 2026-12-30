import BYlGrid
import BQrIncrement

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

/-- Keep the current layer on the smooth terms and on every cofactor.
    The outer prime itself has its original coefficient. -/
def BYmBase (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n r v : X) : Prop :=
  ∃ s b, BOTotal Q e o (BFsKeep Q o
      (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) G) n s ∧
    BOScan Q e o (BLAt Q e o G (BFsKeep Q o
      (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) F) n) o n b ∧
    IntrinsicSum Q s b v

/-- The remaining contribution is the depth times the signed sum of
    the same prime columns, including when the depth is zero. -/
theorem bym_base (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (fac : BBFactors Q e o G) (hn : rc_count Q e o n) (cut : BYlCut Q e o n r) :
    (∃ v, BYmBase Q e o F G n r v) ∧ ∀ v u t x, BYmBase Q e o F G n r v →
      BYlPart Q e o G n r u → am_mul Q e o i u t → BOTotal Q e o G n x →
      IntrinsicSum Q v t x := by
  have data := (bo_layer w src path).2
  obtain ⟨hr,_,z,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
  obtain ⟨j,hj,nj,cover,only⟩ := bqr_cover w hr
  obtain ⟨y,full⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨a,h,inside,outer,ah⟩ := bqr_fold w data fac hr rr hj nj cover hn nz full
  obtain ⟨b,k,l,base,step,ik,bl⟩ := bqr_increment w src one path hr rr hj nj cover hn nz outer
  have inner := bqr_inside w cover only inside
  obtain ⟨q,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  refine ⟨⟨q,a,b,inner,(bqr_weight w hr rr cover only nz).mp base,ab⟩,?_⟩
  rintro v u t x ⟨c,d,left,right,cd⟩ part iu read
  have ca := bk_same w (bo_sum_data w (bfs_keep w data (bsm_test w hr))) left inner
  have db := bk_same w (bl_at_data w data (bfs_keep w src (bqr_test w hj nj)) hn)
    ((bqr_weight w hr rr cover only nz).mpr right) base
  have ku := byl_same w data hr rr hn nz ((bqr_weight w hr rr cover only nz).mp step) part
  have vl := defect_assoc w ((ag_rows w ca db am_refl).mp cd) bl ah
  exact (ag_rows w am_refl (am_congr w ik iu am_refl ku)
    (bk_same w (bo_sum_data w data) full read)).mp vl

#print axioms BYmBase
#print axioms bym_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
