import BEnCorners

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
variable {E₀ : X → Prop}

/-- For any given table T, read k from T(2) = 2+k. Add the prescribed
    number of corners back to the unmarked cells and use the second
    difference of T at p. Neither a depth nor a grid size is supplied. -/
def BEnMatch (Q : X → X → Prop) (e o A B q : X) (R T : X → X → Prop) (p : X) : Prop :=
  ∃ t k l m c r x u y N,
    T q t ∧ IntrinsicSum Q q k t ∧ rpow_at Q e o q k l ∧
    am_mul Q e o p p m ∧ CountRead Q e o (BVLeft Q e o A B p R) m c r ∧
    BGdJump Q e o T p x ∧ IntrinsicSum Q e p u ∧ IntrinsicSum Q u k y ∧
    IntrinsicSum Q c l N ∧ IntrinsicSum Q N x y

theorem ben_two (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (read : BOTotal Q e o G q t) : IntrinsicSum Q q i t := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have one := bk_unit w (bu_start am_refl am_refl) path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨v,qv⟩ := data.1 q prime.1 prime.2.1
  have vi := (bgd_jump w data prime qv).mp ((bhq_depth w hA hB mask path two prime).mpr am_refl)
  have start : BOScan Q e o G o e e :=
    bo_next (rc_null am_refl) (bo_start am_refl am_refl) (zero e).1
      (.inl ⟨cd_zero w (count_one w) am_refl,e,one,(zero e).1⟩)
  have first : BOTotal Q e o G e e :=
    bo_next (rc_null am_refl) (bo_start am_refl am_refl) (zero e).1
      (.inl ⟨cd_zero w (count_one w) am_refl,e,start,(zero e).1⟩)
  obtain ⟨a,ev⟩ := grp.reversible.toProbeSum.total e v
  obtain ⟨b,qv'⟩ := grp.reversible.toProbeSum.total q v
  have hit := cd_zero w prime.1 (show SameRow Q o o from am_refl)
  have scan := bo_next (count_one w) start two (.inl ⟨hit,v,qv,ev⟩)
  have total := bo_next (count_one w) first two (.inl ⟨hit,a,scan,az_rotate w two ev qv'⟩)
  exact (ag_rows w am_refl vi (bk_same w (bo_sum_data w data) total read)).mp qv'

/-- At one retained prime with the given cell loss, the table detects
    precisely the exponent of the loss including infinity. -/
theorem ben_match (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p m) (rest : CountRead Q e o (BVLeft Q e o A B p R) m c r)
    (grid : BUCount Q e o A B p N) (loss : IntrinsicSum Q c l N)
    (pow : rpow_at Q e o q j l) :
    BEnMatch Q e o A B q R (BOTotal Q e o G) p ↔ SameRow Q i j := by
  have grp := an_group w
  have layer := (bu_reading w hA hB mask).2.2.2 i G path
  obtain ⟨g,pg⟩ := layer.1.1 p hp.1 hp.2.1
  obtain ⟨u,ep⟩ := grp.reversible.toProbeSum.total e p
  obtain ⟨y,ui⟩ := grp.reversible.toProbeSum.total u i
  have ng := layer.2.2.1 p N u y g hp keep grid ep ui pg
  constructor
  · rintro ⟨t,k,L',m',c',r',x,U',Y',N',read,qk,qpow,sq,left,jump,ep',uk,cl,nx⟩
    have ik := grp.cancel (ben_two w hA hB mask two prime path read) qk am_refl
    have gx := (bgd_jump w layer.1 hp pg).mp jump
    have uy := grp.single ((ag_rows w (grp.single ep ep') ik am_refl).mp ui) uk
    have nn := grp.cancel (an_swap w ((ag_rows w am_refl gx uy).mp ng)) (an_swap w nx) am_refl
    have cc := (count_read_unique w (T:=BVLeft Q e o A B p R) (U:=BVLeft Q e o A B p R)
      (fun _ _ _ _ ab => ⟨fun h => bv_left_move w h ab,fun h => bv_left_move w h (am_rev ab)⟩)
      rest left (am_congr w pp sq am_refl am_refl)).1
    have ll := grp.cancel ((ag_rows w cc am_refl nn).mp loss) cl am_refl
    exact am_trans ik ((rpow_faithful w two qpow pow).mp (am_rev ll))
  intro ij
  obtain ⟨t,read⟩ := layer.2.1.1 q prime.1 prime.2.1
  exact ⟨t,i,l,m,c,r,g,u,y,N,read,ben_two w hA hB mask two prime path read,
    rpow_move w pow am_refl (am_rev ij) am_refl,pp,rest,
    (bgd_jump w layer.1 hp pg).mpr am_refl,ep,ui,loss,ng⟩

#print axioms BEnMatch
#print axioms ben_two
#print axioms ben_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
