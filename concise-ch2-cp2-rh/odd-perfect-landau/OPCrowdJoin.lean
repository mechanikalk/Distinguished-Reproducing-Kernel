import OPCrowd

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {S : X → Prop}

/-- A missing prime cannot reappear in the product of the
    remaining prime rows. -/
theorem op_crowd_miss (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S k z) (hp : CountPrime Q e o p)
    (rest : ∀ q, S q → CountPrime Q e o q ∧ ¬ SameRow Q q p) : ¬ CountDvd Q e o p z := by
  refine op_row_induct prod (fun U _ x =>
    (∀ q, U q → CountPrime Q e o q ∧ ¬ SameRow Q q p) → ¬ CountDvd Q e o p x) ?_ ?_ rest
  · rintro _ _ x _ _ xe _ ⟨i,hi,pi⟩
    exact hp.2.2.1 (factor_one w hp.1 hi (am_move w pi am_refl am_refl xe)).1
  intro U V q i j x y hit hq drop old ih _ qx all py
  obtain ⟨prime,diff⟩ := all q hit
  have miss := ih (fun r vr => all r ((drop r).mp vr).1)
  obtain ⟨a,ha,pa⟩ :=
    (count_euclid w hp hq (op_row_counts w old).2 qx py).resolve_right miss
  have ae := (prime.2.2.2 p a hp.1 ha pa).resolve_left hp.2.2.1
  exact diff (am_congr w pa (am_one_right w (cd_axis w hp.1)) am_refl ae)

/-- The squares of distinct prime rows all divide one count
    exactly when the square of their product divides it. -/
theorem op_crowd_join (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S k z) (marks : ∀ p, S p → CountPrime Q e o p)
    (zz : am_mul Q e o z z y) (hv : rc_count Q e o v) :
    CountDvd Q e o y v ↔ ∀ p h, S p → am_mul Q e o p p h → CountDvd Q e o h v := by
  constructor
  · intro yv p h hit pp
    have pz := op_delete_divides w prod p hit
    exact cd_trans w (op_pair_dvd w (marks p hit).1 (op_row_counts w prod).2 pz pz pp zz) yv
  refine op_row_induct prod (fun U _ x => (∀ p, U p → CountPrime Q e o p) →
    ∀ y, am_mul Q e o x x y →
    (∀ p h, U p → am_mul Q e o p p h → CountDvd Q e o h v) → CountDvd Q e o y v)
    ?_ ?_ marks y zz
  · intro U i x _ _ xe _ y xx _
    have ye := am_congr w xx am_one_left xe xe
    exact ⟨v,hv,am_move w am_one_left (am_rev ye) am_refl am_refl⟩
  intro U V p i j x z hit hp drop old ih _ px all y zz squares
  have prime := all p hit
  have hx := (op_row_counts w old).2
  obtain ⟨a,ha,pp⟩ := cd_mul w hp hp
  obtain ⟨b,hb,xx⟩ := cd_mul w hx hx
  have free := op_crowd_miss w old prime
    (fun q vq => ⟨all q ((drop q).mp vq).1,((drop q).mp vq).2⟩)
  have bv := ih (fun q vq => all q ((drop q).mp vq).1) b xx
    (fun q h vq qq => squares q h ((drop q).mp vq).1 qq)
  exact crt_product_dvd w ha hb (aq_quad w px px pp xx zz)
    (op_lock_coprime w prime hx free pp xx) (squares p a hit pp) bv

#print axioms op_crowd_miss
#print axioms op_crowd_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
