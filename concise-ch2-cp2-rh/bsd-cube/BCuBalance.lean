import BCuTrace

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

/-- At any pass j the original weight plus j+1 is exactly the
    number of unmarked cells plus the number of corners. -/
theorem bcu_weight (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (grid : BUCount Q e o A B p N) (path : BORepeat Q e o (BUCoeff Q e o A B h) j I)
    (ej : IntrinsicSum Q e j b) (weight : BLWeight Q e o I p x) : IntrinsicSum Q x b N := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have layer := (bu_reading w hA hB mask).2.2.2 j I path
  have data := layer.1
  have unit := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨v,pv⟩ := data.1 p hp.1 hp.2.1
  have vx := bl_prime w data unit (bl_data w data) (bl_reproduce w data unit) hp pv weight
  obtain ⟨T,ep⟩ := plus e p
  obtain ⟨S,tj⟩ := plus T j
  have nv := layer.2.2.1 p N T S v hp keep grid ep tj pv
  obtain ⟨Y,xb⟩ := plus x b
  have vy := az_rotate w vx xb (an_swap w (bp_swap w ep tj ej))
  exact (ag_rows w am_refl am_refl (grp.cancel vy (an_swap w nv) am_refl)).mp xb

/-- The same count enters the signed total from the unmodified mask.
    If u is the actual total plus its middle scan, u+N equals the
    double total of the indices plus j+1. -/
def BCuBalance (Q : X → X → Prop) (e o A B h p N : X) : Prop :=
  ∀ j I, BORepeat Q e o (BUCoeff Q e o A B h) j I → ∀ b, IntrinsicSum Q e j b →
    (∀ x, BLWeight Q e o I p x → IntrinsicSum Q x b N) ∧
    ∀ a v s z u t, rc_count Q e o a → IntrinsicSum Q a e p →
      BOTotal Q e o I p v → BOScan Q e o (BLRest Q e o I (BLWeight Q e o I) p) o a s →
      BOTotal Q e o (BLIndex Q) p z → IntrinsicSum Q v s u → IntrinsicSum Q z b t →
      IntrinsicSum Q u N t

theorem bcu_balance (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (grid : BUCount Q e o A B p N) : BCuBalance Q e o A B h p N := by
  intro j I path b ej
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have weights := bl_data w data
  refine ⟨fun _ => bcu_weight w hA hB mask hp keep grid path ej,?_⟩
  intro a v s z u t ha ap total mid index vs zb
  obtain ⟨x,px⟩ := weights.1 p hp.1 hp.2.1
  obtain ⟨l,sx⟩ := (an_group w).reversible.toProbeSum.total s x
  have vl := bl_cut w data unit weights (bl_reproduce w data unit) hp.1 hp.2.1 hp.2.2.1
    ha ap px total mid index sx
  exact az_rotate w (defect_assoc w vs sx vl)
    (bcu_weight w hA hB mask hp keep grid path ej px) zb

/-- The same primes can be required to witness sign changes on
    every earlier layer whenever a later layer fades. -/
def BCuGrid (Q : X → X → Prop) (e o A B h n : X) (G : X → X → Prop) (p : X) : Prop :=
  ¬ CountDvd Q e o p h ∧ ∃ m c r N, am_mul Q e o p p m ∧
    CountRead Q e o (BVLeft Q e o A B p G) m c r ∧ BUCount Q e o A B p N ∧
    IntrinsicSum Q c n N ∧ BCuBalance Q e o A B h p N

theorem bcu_signed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (grid : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → BCuGrid Q e o A B h n G p)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) j)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p r ∧ BCuGrid Q e o A B h n G p ∧
      BSpSame Q e o (BUCoeff Q e o A B h) i p := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨I,path⟩ := bo_supply (F := BUCoeff Q e o A B h) hi
  have last := (bsp_split w src path (count_one w) ij).mp fade
  obtain ⟨b,hb,nb,test⟩ := bv_join w (bv_keep hr nr) (bv_keep ht nt)
  obtain ⟨p,hp,pb,same⟩ := bsp_witness w hA hB mask path (am_one_live w) last hb nb
  exact ⟨p,hp,(test p hp pb).1,grid p hp (test p hp pb).2,same⟩

#print axioms bcu_weight
#print axioms BCuBalance
#print axioms bcu_balance
#print axioms BCuGrid
#print axioms bcu_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
