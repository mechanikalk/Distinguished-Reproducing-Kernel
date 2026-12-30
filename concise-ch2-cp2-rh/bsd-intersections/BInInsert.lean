import BInEdge
import BInLast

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- At the last contributing order at m, the term carrying the
    signed prime label vanishes. The new value is j times the old one. -/
theorem bin_insert_at (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (fac : BBFactors Q e o F)
    (path : BInStack Q e o F i G) (ij : IntrinsicSum Q i e j)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m)
    (pm : ¬ CountDvd Q e o p m) (pn : am_mul Q e o p m n)
    (atM : ∀ v, G m v → SameRow Q v x)
    (next : ∀ v, BInPass Q e o G m v → SameRow Q v o)
    (hit : BInPass Q e o G n y) : am_mul Q e o j x y := by
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  have src := (bin_layer w data path).2
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨u,mu⟩ := (bin_data w src).1 m hm nm
  obtain ⟨v,mv⟩ := (bo_repeat_data w src).1 m hm nm
  obtain ⟨b,c,au,jv,bc⟩ := bin_edge w data fac hp pa path ij m n u v y hm pm pn mu mv hit
  have bo := (am_zero w au).mpr (.inr (next u mu))
  exact am_move w jv am_refl (bin_full w src hm nm atM next mv)
    ((rc_add_zero w bo).mp (an_swap w bc))

/-- The rule iterates. Once p has been inserted, every subsequent
    order vanishes at the new product as well. -/
theorem bin_insert (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (fac : BBFactors Q e o F)
    (path : BInStack Q e o F i G) (ij : IntrinsicSum Q i e j)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m)
    (pm : ¬ CountDvd Q e o p m) (pn : am_mul Q e o p m n)
    (last : BInLast Q e o G m x) (jx : am_mul Q e o j x y) :
    BInLast Q e o (BInPass Q e o G) n y := by
  constructor
  · intro v hit
    have jv := bin_insert_at w data fac path ij hp hm pm pn last.1
      (last.2 o G (bin_begin am_refl)) hit
    exact am_congr w jv jx am_refl am_refl
  intro l H after v hit
  obtain ⟨⟨_,prev⟩,zero,next⟩ := bin_later w last after
  obtain ⟨k,all⟩ := bin_follow w path prev
  obtain ⟨s,ks⟩ := (an_group w).reversible.toProbeSum.total k e
  have sv := bin_insert_at w data fac all ks hp hm pm pn zero next hit
  exact (am_zero w sv).mpr (.inr am_refl)

#print axioms bin_insert_at
#print axioms bin_insert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
