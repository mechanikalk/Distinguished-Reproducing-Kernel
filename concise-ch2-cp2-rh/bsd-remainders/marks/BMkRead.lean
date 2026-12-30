import BMkCells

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

/-- Remove a single given hit, preserving both outputs of the
    original grid scan. The old count and index sum are common. -/
theorem bmk_take (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p m)
    (read : CountRead Q e o (BVLeft Q e o A o p (fun _ _ => False)) m c s)
    (pt : BUPoint Q e o A o x y) (cell : BVCell Q e o p x y i)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (im : Within Q e o i m) :
    ∃ a u, CountRead Q e o (BVLeft Q e o A o p (BVInsert Q (fun _ _ => False) x y)) m a u ∧
      IntrinsicSum Q a e c ∧ IntrinsicSum Q u i s := by
  have hit := bv_hit w hA (.inl (rc_null am_refl)) hp pt cell
  have seen : BQSeen Q e o (BVLeft Q e o A o p (fun _ _ => False)) m i :=
    ⟨hi,ni,im,hit,fun ⟨_,_,no,_⟩ => no⟩
  obtain ⟨a,u,rest,ae,ui⟩ := ba_take w read (fun _ _ => bv_left_move w) seen
  exact ⟨a,u,bv_scan rest (bv_cut w hp pp cell),ae,ui⟩

/-- The common remaining affine count complements the actual
    depth-one coefficient at the same prime. -/
theorem bmk_count (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (mask : BUMask Q e o A o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (grid : BUCount Q e o A o p N)
    (ac : IntrinsicSum Q a e c) (cn : IntrinsicSum Q c e N)
    (got : BODiv Q e o (BUCoeff Q e o A o h) p v) :
    IntrinsicSum Q a v p := by
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have hh := ((bu_mask w hA zero).2 h mask).1
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have oe := (grp.reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨T,ep⟩ := plus e p
  obtain ⟨S,te⟩ := plus T e
  have nv := be_prime w hA zero hh (bo_more (bo_begin am_refl) oe) hp keep grid ep te got
  obtain ⟨j,cj⟩ := plus c v
  have jt := rc_injective w (bp_swap w cn nv cj) te am_refl
  obtain ⟨b,ab⟩ := plus a v
  have same := rc_injective w (bp_swap w ac cj ab) (an_swap w ep) jt
  exact (ag_rows w am_refl am_refl same).mp ab

#print axioms bmk_take
#print axioms bmk_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
