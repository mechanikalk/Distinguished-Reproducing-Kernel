import AbcPairUniform
import AbcSquarePower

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

variable {A B C : X → Prop}

/-- Test every further multiplier that the spare power in the
    height comparison allows. The unit is among them. -/
def AbcOutsideAt (Q : X → X → Prop) (e o a b : X) (A B C : X → Prop) (k v : X) : Prop :=
  ∀ q m t, rc_count Q e o q → (¬ SameRow Q q o) →
    rpow_at Q e o q k m → Within Q e o m v → am_mul Q e o v q t →
      AbcGapOutside Q e o a b A B C t

theorem abc_outside_unit (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (all : AbcOutsideAt Q e o a b A B C k v) : AbcGapOutside Q e o a b A B C v := by
  have ek : rpow_at Q e o e k e :=
    hk (fun i => rpow_at Q e o e i e)
      (fun _ io => rpow_null am_unit io am_refl)
      (fun _ _ prev step => rpow_succ prev step am_one_left)
  obtain ⟨p,hp,pv⟩ := (rc_cases hv).resolve_left nv
  exact all e e v (count_one w) (am_one_live w) ek ⟨p,hp,an_swap w pv⟩
    (am_one_right w (cd_axis w hv))

/-- The same estimates at s²q yield c² ≤ 2s²q. At exponent k
    the q^k cost can therefore be paid from s². -/
theorem abc_allowed_factor (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s v)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (vq : am_mul Q e o v q t)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (ga : Within Q e o g a) (gb : Within Q e o g b)
    (hit : AbcAccept Q e o a b A B C t g)
    (two : IntrinsicSum Q e e d) (dk : rpow_at Q e o d k j)
    (qk : rpow_at Q e o q k m) (mv : Within Q e o m v)
    (read : AbcReading Q e o c s k j x y z) : Within Q e o x z := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have ht := count_mul w (count_mul w hs hs ss) hq vq
  have nt := aq_live w vq (aq_live w ss ns ns) nq
  obtain ⟨l,_,tg⟩ := cd_mul w ht hg
  have div := (abc_accept_iff w point ia ib ic ht hg tg).mp hit
  obtain ⟨u,_,cc⟩ := cd_mul w hc hc
  obtain ⟨p,_,dt⟩ := cd_mul w (rc_succ (count_one w) two) ht
  have up := abc_gap_size_at w point ht nt hg ng ga gb tg div two cc dt
  exact abc_square_power w hc nc hs ns hq nq two cc ss vq dt up dk qk mv read

/-- Apply the residual calculation to the larger pair alone.
    If all the small gaps fail, the least q with m dividing vq
    has kth power strictly greater than v. -/
theorem abc_pair_residual_large (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (pair : AbcLargerPair Q e o a b c m)
    (hk : rc_count Q e o k) (hv : rc_count Q e o v)
    (all : AbcOutsideAt Q e o a b A B C k v) :
    ∃ q x, rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ rpow_at Q e o q k x ∧ Smaller Q e o v x ∧
      ∀ i t, rc_count Q e o i → am_mul Q e o v i t → (CountDvd Q e o m t ↔ CountDvd Q e o q i) := by
  obtain ⟨hm,nm,g,hg,ng,ga,gb,mg⟩ := abc_pair_factor w point pair
  obtain ⟨q,hq,nq,test⟩ := abc_residual w hm nm hv
  obtain ⟨x,qk,hx,_⟩ := abc_power w hq nq hk
  refine ⟨q,x,hq,nq,qk,(abc_order w hx hv).resolve_left ?_,test⟩
  intro xv
  obtain ⟨t,ht,vq⟩ := cd_mul w hv hq
  have mt := (test q t hq vq).mpr (cd_self w hq)
  have hit := (abc_pair_gap w point ia ib ic hm hg ng mg ht).mpr mt
  exact (all q x t hq nq qk xv vq g hg ng hit).elim
    (fun ag => read_no_back w ag ga) (fun bg => read_no_back w bg gb)

#print axioms AbcOutsideAt
#print axioms abc_outside_unit
#print axioms abc_allowed_factor
#print axioms abc_pair_residual_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
