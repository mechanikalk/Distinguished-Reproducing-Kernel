import BQrReturn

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

/-- The weight before the pass contains exactly one more cell on a
    prime grid. Only the unit at one and the prime test enter here. -/
theorem bsm_price (w : rw_marked Q e o f M D P) (data : BOData Q e o G) (one : G e e)
    (hp : CountPrime Q e o p) (after : BLWeight Q e o (BODiv Q e o G) p a)
    (before : BLWeight Q e o G p b) : IntrinsicSum Q a e b := by
  have grp := an_group w
  have out := bo_repeat_data w data
  have oe : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have unit := bk_unit w one (bo_more (bo_begin am_refl) oe)
  obtain ⟨u,gu⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨v,uv⟩ := grp.reversible.toProbeSum.total u e
  have hv := bo_prime_step w data one hp gu uv
  have ub := bl_prime w data one (bl_data w data) (bl_reproduce w data one) hp gu before
  have va := bl_prime w out unit (bl_data w out) (bl_reproduce w out unit) hp hv after
  obtain ⟨c,ec⟩ := grp.reversible.toProbeSum.total e a
  have cb := grp.cancel (az_rotate w uv ec va) ub am_refl
  exact (ag_rows w am_refl am_refl cb).mp (an_swap w ec)

/-- Both consecutive weights multiply the same signed cofactor total
    at a fixed spacing. Here the cofactor need not be the next layer. -/
theorem bsm_row (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (one : G e e) (other : BOData Q e o I)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nz : Within Q e o n z)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (base : BLAt Q e o I
      (BFsKeep Q o (BQrOuter Q e o t) (BLWeight Q e o (BODiv Q e o G))) n d x)
    (step : BLAt Q e o I
      (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n d y)
    (full : BLAt Q e o I
      (BFsKeep Q o (BQrOuter Q e o t) (BLWeight Q e o G)) n d u)
    (iy : am_mul Q e o e y v) : IntrinsicSum Q x v u := by
  obtain ⟨a,b,da,db,ab⟩ := base
  obtain ⟨c,l,dc,dl,cl⟩ := step
  obtain ⟨p,q,dp,dq,pq⟩ := full
  rcases da with ⟨hit,fa⟩|⟨miss,ao⟩
  · have ce := (dc.resolve_right (fun bad => bad.1 hit)).2
    have gp := (dp.resolve_right (fun bad => bad.1 hit)).2
    have hp := bqr_prime w hr rr cover hd nd (within_trans w dn nz) hit
    have data := bk_at_data w other hn
    have yq := am_congr w cl am_one_left ce (data.2.2 d d l q hd nd am_refl dl dq)
    exact ad_right w (an_group w) (bsm_price w src one hp fa gp)
      (am_move w ab am_refl (data.2.2 d d b q hd nd am_refl db dq) am_refl)
      (am_move w iy am_refl yq am_refl) pq
  have co := (dc.resolve_left (fun bad => miss bad.1)).2
  have po := (dp.resolve_left (fun bad => miss bad.1)).2
  have yo := (am_zero w cl).mpr (.inl co)
  exact (rc_add_zero w ((am_zero w iy).mpr (.inr yo))).mpr
    (am_trans ((am_zero w ab).mpr (.inl ao)) (am_rev ((am_zero w pq).mpr (.inl po))))

#print axioms bsm_price
#print axioms bsm_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
