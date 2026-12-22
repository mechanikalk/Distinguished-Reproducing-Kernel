import OPTowerOrdinal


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


/-- A power of q with sum r^x supplies a length s and the
    position of x among the successive powers of j=s−1. -/
def OPTowerKey (Q : X → X → Prop) (e o r q s v : X) : Prop :=
  ∃ j y i b x, rpow_at Q e o q j y ∧ (¬ SameRow Q j o) ∧ IntrinsicSum Q j e s ∧
    DivisorRead Q e o y i b ∧ rpow_at Q e o r x b ∧ OPTowerBucket Q e o j x v

/-- Two increasing prime bases cannot give the same key. -/
theorem op_tower_key_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (hz : CountPrime Q e o z) (qz : Smaller Q e o q z)
    (left : OPTowerKey Q e o r q s v) (right : OPTowerKey Q e o r z t u)
    (st : SameRow Q s t) (vu : SameRow Q v u) : False := by
  obtain ⟨j,y,i,b,x,first,nj,je,scan,rx,low⟩ := left
  obtain ⟨k,a,h,c,g,second,_,ke,read,rg,m,n,km,kn,small,top⟩ := right
  have kj := rc_injective w ke je (am_rev st)
  have hj := rpow_count first
  obtain ⟨l,_,jx⟩ := cd_mul w hj (rpow_count rx)
  have leap := (op_tower_step w two hr odd hq oq hz nj first scan rx
    (rpow_move w second am_refl kj am_refl) read rg qz jx).2
  exact op_tower_bucket_unique w hj jx leap low
    ⟨m,n,rpow_move w km kj am_refl am_refl,am_move w kn kj am_refl am_refl,small,top⟩ vu

theorem op_tower_key_unique (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (hz : CountPrime Q e o z) (oz : ¬ CountDvd Q e o d z)
    (left : OPTowerKey Q e o r q s v) (right : OPTowerKey Q e o r z t u)
    (st : SameRow Q s t) (vu : SameRow Q v u) : SameRow Q q z := by
  have qz := (op_bound w hq.1 hz.1).resolve_right fun zq =>
    op_tower_key_order w two hr odd hz oz hq zq right left (am_rev st) (am_rev vu)
  have zq := (op_bound w hz.1 hq.1).resolve_right fun qz =>
    op_tower_key_order w two hr odd hq oq hz qz left right st vu
  exact count_bound_antisymm w qz zq

#print axioms OPTowerKey
#print axioms op_tower_key_order
#print axioms op_tower_key_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
