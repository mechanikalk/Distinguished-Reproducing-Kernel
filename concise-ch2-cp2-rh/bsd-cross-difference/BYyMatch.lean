import BYyPair
import BYyLocal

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

/-- At an arbitrary retained prime there is a forced defect m. On
    each endpoint it accounts for the entire signed discrepancy. -/
theorem byy_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) k H)
    (first : BCuList Q e o A B i F) (second : BCuList Q e o A B j R)
    (sum : IntrinsicSum Q i j k) :
    ∃ m, rc_count Q e o m ∧ BYyCopies Q e o A B p k (fun x y => F x y ∨ R x y) G H m ∧
    (∀ δ, BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H p δ ↔ SameRow Q δ m) ∧
    (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G → ∀ x y, F x y → ¬ R x y) ∧
    (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ↔ SameRow Q m o) ∧
    (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ↔ BYyBounded Q e o (BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H)) ∧
    (BYySmall Q e o (BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H) ↔
      BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ∨ BOFades Q e o (BUCoeff Q e o A B h) k) ∧
    (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G →
      (∀ n u v, rc_count Q e o n → ¬ SameRow Q n o →
        BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G n u → BOTotal Q e o H n v → SameRow Q u v) ∧
      (BYySmall Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G) ↔ BOFades Q e o (BUCoeff Q e o A B h) k)) := by
  obtain ⟨_,_,_,_,all,both,un,_,sk,apart⟩ := byy_pair w first second sum
  have hq := bsg_length both
  obtain ⟨m,hm,⟨v,hv,qv⟩,copies⟩ := byy_extra w hA hB mask path hp keep ph right all un hq sk
  have test := byy_probe w hA hB mask nh path hp keep ph right hm copies
  refine ⟨m,hm,copies,byy_at w hA hB mask path hp hm copies,?_,test⟩
  intro pass
  exact apart.mp (ro_proper w (roc_nonnegative w hq) (roc_nonnegative w hv)
    ((ag_rows w am_refl am_refl (test.1.mp pass)).mp qv)).1

/-- The test uses just the original layer at the prime endpoint. -/
def BYyFit (Q : X → X → Prop) (e o A B h k : X) (F G : X → X → Prop) : Prop :=
  ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BYyHit Q e o A B p k F G

theorem byy_match (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (first : BCuList Q e o A B i F) (second : BCuList Q e o A B j R)
    (sum : IntrinsicSum Q i j k) :
    BYyFit Q e o A B h k (fun x y => F x y ∨ R x y) G ↔ ∀ x y, F x y → ¬ R x y := by
  obtain ⟨hk,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have unit := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨s,q,I,_,all,both,un,_,sk,apart⟩ := byy_pair w first second sum
  have hq := bsg_length both
  have grp := an_group w
  constructor
  · rintro ⟨p,hp,_,a,b,empty,full,ba⟩
    obtain ⟨_,_,_,_,r,base,obs,_,⟨v,hv,jv⟩,drop⟩ := byy_short w hA hB hp all
    have hit : BYyHit Q e o A B p k I G :=
      ⟨a,b,empty,byy_move (fun x y => (un x y).symm) full,ba⟩
    have ck := (byy_local w data unit hp hk base obs).mp hit
    have jk := grp.cancel drop ck am_refl
    obtain ⟨m,vm⟩ := grp.reversible.toProbeSum.total v q
    have mo : IntrinsicSum Q r o k := (rc_add_zero w am_refl).mpr jk
    have zero := grp.cancel (az_rotate w jv vm sk) mo am_refl
    exact apart.mp (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w hq)
      ((ag_rows w am_refl am_refl zero).mp vm)).2
  intro none
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨p,_,hp,_,keep,loss⟩ := bv_witness w
    (bv_join w (bv_keep hh nh) (bcu_loss w hA hB all))
  obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
  obtain ⟨m,a,b,pp,scan,ae⟩ := bv_first grid
  have base : BARead Q e o A B p (fun _ _ => False) a b := ⟨m,pp,scan⟩
  obtain ⟨_,⟨l,c,d,pl,rest,ce⟩,rs⟩ := loss N grid
  have obs : BARead Q e o A B p I c d := ⟨l,pl,rest⟩
  obtain ⟨_,cs⟩ := grp.reversible.toProbeSum.total c s
  have ta := grp.cancel (an_swap w (bp_swap w ce rs cs)) (an_swap w ae) am_refl
  have eq := (rc_add_zero w (apart.mpr none)).mp sk
  obtain ⟨u,v,empty,full,vu⟩ := (byy_local w data unit hp hk base obs).mpr
    ((ag_rows w am_refl eq ta).mp cs)
  exact ⟨p,hp,keep,u,v,empty,byy_move un full,vu⟩

#print axioms byy_test
#print axioms BYyFit
#print axioms byy_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
