import AbcLayerPrefix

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- Test each positive prime power p^(n+1) of a against a
    selected height carrying p^(2n+1). Different powers are
    allowed to use different heights through the same cutoff. -/
def AbcLayerRead (Q : X → X → Prop) (e o j Y a : X) : Prop :=
  ∀ p n s t u b c, CountPrime Q e o p → rc_count Q e o n →
    IntrinsicSum Q n e s → IntrinsicSum Q n n t → IntrinsicSum Q t e u →
    rpow_at Q e o p s b → rpow_at Q e o p u c → CountDvd Q e o b a →
    ∃ h, rc_count Q e o h ∧ Within Q e o h Y ∧ AbcEarlyHeight Q e o j h ∧
      CountDvd Q e o c h

/-- Those separate witnesses characterize divisibility by a
    single count a in the least input, including all repetitions. -/
theorem abc_layer_read (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hY : rc_count Q e o Y) (first : AbcFirstInput Q e o j Y x)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) :
    CountDvd Q e o a x ↔ AbcLayerRead Q e o j Y a := by
  constructor
  · intro ax p n s t u b c hp hn ns nn tu ps pu ba
    exact (abc_layer_power w hj hY first hp hn ns nn tu ps pu).mp (cd_trans w ba ax)
  intro all
  apply (multiplicity_order w ha na first.1 first.2.1).mpr
  intro p s k hp sa kx
  rcases rc_cases (tally_output w (hit_weight w p) sa) with so|⟨n,hn,ns⟩
  · exact ⟨k,tally_output w (hit_weight w p) kx,an_swap w ((rc_add_zero w so).mpr am_refl)⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,nn⟩ := plus n n
  obtain ⟨u,tu⟩ := plus t e
  obtain ⟨⟨b,ps,ba⟩,_⟩ := multiplicity_greatest w hp sa
  obtain ⟨c,pu,_⟩ := abc_power w hp.1 hp.2.1 (rc_succ (count_add w hn hn nn) tu)
  exact (multiplicity_power_test w hp kx ps).mp ((abc_layer_power w hj hY first hp hn ns nn tu ps pu).mpr
    (all p n s t u b c hp hn ns nn tu ps pu ba))

#print axioms AbcLayerRead
#print axioms abc_layer_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
