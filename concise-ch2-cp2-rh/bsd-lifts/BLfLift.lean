import BLfRead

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

/-- A single free lift matches both signs through every prime
    up to s. It agrees after any earlier deletions, even on the
    index sum. Each fixed lift separates from the old position
    outside a finite exceptional set of primes. -/
theorem blf_lift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (old : BUClosed Q e o A B C) (cx : C x)
    (pt : BUPoint Q e o A B x y) (neg : IntrinsicSum Q y z o)
    (live : BULive Q e o A B u) (free : BUFree Q e o A B C u)
    (hs : rc_count Q e o s) :
    ∃ x₁ y₁ z₁, BUPoint Q e o A B x₁ y₁ ∧ BUPoint Q e o A B x₁ z₁ ∧
      IntrinsicSum Q y₁ z₁ o ∧ BUSpan Q e o A B C u x₁ ∧ BUFree Q e o A B C x₁ ∧
      ¬ BUSpan Q e o A B C x₁ u ∧
      (∀ p, CountPrime Q e o p → Within Q e o p s →
        (∀ i, (BVCell Q e o p x y i ↔ BVCell Q e o p x₁ y₁ i) ∧
              (BVCell Q e o p x z i ↔ BVCell Q e o p x₁ z₁ i)) ∧
        ∀ F m a b,
          (CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x y)) m a b ↔
           CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x₁ y₁)) m a b) ∧
          (CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x z)) m a b ↔
           CountRead Q e o (BVLeft Q e o A B p (BVInsert Q F x₁ z₁)) m a b)) ∧
      BVOutside Q e o (fun p => ∀ a b i, BVCell Q e o p x a i → BVCell Q e o p x₁ b i → False) := by
  obtain ⟨q,hq,nq,cover⟩ := count_common_multiple w hs
  obtain ⟨v,uv,miss,no⟩ := free.2 u bu_seed free.1
  have atV := (bu_span w old live).1 v uv
  obtain ⟨a,⟨b,ab⟩,poles,va,fa⟩ :=
    bsim_meet w hA hB mask nh old hq nq v atV (bu_replace free uv miss)
  have ax : ¬ SameRow Q a x := fun eq => fa.1 (old.2.1 x a cx (am_rev eq))
  obtain ⟨r,t,m,d,chord⟩ := bcu_secant w hA hB ab pt ax
  obtain ⟨fr,same⟩ := bcu_exchange w old fa cx chord
  have xr : ¬ SameRow Q x r := fun eq => fr.1 (old.2.1 x r cx eq)
  obtain ⟨g,tg,_⟩ := (an_group w).inverse t
  have rt := chord.2.2.1
  refine ⟨r,g,t,bcu_reverse w rt tg,rt,an_swap w tg,
    bu_nested uv (bu_nested va ((same r).mpr bu_seed)),fr,
    fun ru => no (bu_nested va ((same u).mpr ru)),?_,bv_apart w pt.1 rt.1 xr⟩
  intro p hp ps
  have atP := poles p hp (cover p hp.1 hp.2.1 ps)
  have cells := fun i => blf_cells (i := i) w hp hA hB chord xr atP neg tg
  exact ⟨cells,fun _ _ _ _ =>
    ⟨blf_read w (fun i => (cells i).1),blf_read w (fun i => (cells i).2)⟩⟩

#print axioms blf_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
