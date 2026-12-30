import BHwReturn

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

/-- Count each appearance of a prime outside the fixed exclusion.
    A prime can already divide the previous product. -/
def BRcProduct (Q : X → X → Prop) (e o t j u : X) : Prop :=
  ∀ R : X → X → Prop, (∀ i, SameRow Q i o → R i e) →
    (∀ i k d p v, R i d → IntrinsicSum Q i e k → CountPrime Q e o p →
      ¬ CountDvd Q e o p t → am_mul Q e o p d v → R k v) → R j u

theorem brc_data (w : rw_marked Q e o f M D P) (prod : BRcProduct Q e o t j u) :
    rc_count Q e o j ∧ rc_count Q e o u ∧ ¬ SameRow Q u o :=
  prod (fun i d => rc_count Q e o i ∧ rc_count Q e o d ∧ ¬ SameRow Q d o)
    (fun _ io => ⟨rc_null io,count_one w,am_one_live w⟩)
    (fun _ _ _ _ _ prev ik hp _ pd =>
      ⟨rc_succ prev.1 ik,count_mul w hp.1 prev.2.1 pd,aq_live w pd hp.2.1 prev.2.2⟩)

/-- A prime divisor can be removed at any position. Commute the
    last factor past that occurrence, retaining all the other factors. -/
theorem brc_sub (w : rw_marked Q e o f M D P)
    (prod : BRcProduct Q e o t j u) (hp : CountPrime Q e o p) (div : CountDvd Q e o p u) :
    ∃ l v, BRcProduct Q e o t l v ∧ IntrinsicSum Q l e j ∧ am_mul Q e o p v u := by
  refine (prod (fun i d => BRcProduct Q e o t i d ∧
    (CountDvd Q e o p d → ∃ l v, BRcProduct Q e o t l v ∧
      IntrinsicSum Q l e i ∧ am_mul Q e o p v d)) ?_ ?_).2 div
  · intro i io
    refine ⟨fun _ start _ => start i io,?_⟩
    rintro ⟨b,hb,pb⟩
    exact (hp.2.2.1 (factor_one w hp.1 hb pb).1).elim
  rintro i k d q z ⟨prev,drop⟩ ik hq qt qd
  refine ⟨fun R start step => step i k d q z (prev R start step) ik hq qt qd,?_⟩
  intro pz
  rcases count_euclid w hp hq.1 (brc_data w prev).2.1 qd pz with pq|pd
  · exact ⟨i,d,prev,ik,am_move w qd (am_rev (bhc_prime w hp hq pq)) am_refl am_refl⟩
  obtain ⟨l,v,rest,li,pv⟩ := drop pd
  obtain ⟨a,_,qv⟩ := cd_mul w hq.1 (brc_data w rest).2.1
  exact ⟨i,a,fun R start step => step l i v q a (rest R start step) li hq qt qv,
    ik,packet_commute w qv pv qd⟩

theorem brc_distinct (prod : BIcProduct Q e o t j u) : BRcProduct Q e o t j u :=
  fun R start step => prod R start (fun i k d p v prev ik hp pt _ pd =>
    step i k d p v prev ik hp pt pd)

/-- At exponent zero the product starts at the unit, even if the
    power uses another representative. Positive powers work as given. -/
theorem brc_power (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t) (pow : rpow_at Q e o p j u) :
    (∃ v, BRcProduct Q e o t j v ∧ SameRow Q u v) ∧
    (¬ SameRow Q j o → BRcProduct Q e o t j u) := by
  refine rpow_induct pow (fun i a => (∃ v, BRcProduct Q e o t i v ∧ SameRow Q a v) ∧
    (¬ SameRow Q i o → BRcProduct Q e o t i a)) ?_ ?_
  · exact fun i _ io ae => ⟨⟨e,fun _ start _ => start i io,ae⟩,fun ni => (ni io).elim⟩
  rintro i k a b _ ⟨⟨v,prod,av⟩,_⟩ ik pa
  have next : BRcProduct Q e o t k b :=
    fun R start step => step i k v p b (prod R start step) ik hp pt
      (am_move w pa am_refl av am_refl)
  exact ⟨⟨b,next,am_refl⟩,fun _ => next⟩

#print axioms BRcProduct
#print axioms brc_data
#print axioms brc_sub
#print axioms brc_distinct
#print axioms brc_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
