import BPgRest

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

/-- A nonzero entry above some prime outside t. Its index is greater
    than one and coprime to t. -/
theorem bpg_pick (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ b x, rc_count Q e o b ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q b e ∧
      BSpAvoid Q e o t b ∧ G b x ∧ ¬ SameRow Q x o := by
  obtain ⟨q,_,hq,_,⟨b,x,first⟩,qt⟩ := bv_witness w
    (bv_join w (bsl_first w hA hB mask nh path) (bv_keep ht nt))
  obtain ⟨hb,nb,qb,avoid⟩ := bsl_prime w hq first
  exact ⟨b,x,hb,nb,fun be => bsp_avoid_unit w b q hq qb (cd_move w qb am_refl be),
    avoid t qt,first.1,first.2.1⟩

/-- Pick twice, excluding the first support at the second pick.
    The product is composite, coprime to p and nonzero in this layer.
    This works also at depth zero. -/
theorem bpg_witness (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (hp : CountPrime Q e o p) :
    ∃ b d k z, rc_count Q e o b ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q b e ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ ¬ SameRow Q d e ∧ am_mul Q e o b d k ∧
      ¬ CountDvd Q e o p k ∧ G k z ∧ ¬ SameRow Q z o := by
  obtain ⟨b,x,hb,nb,be,bp,bx,nx⟩ := bpg_pick w hA hB mask nh path hp.1 hp.2.1
  obtain ⟨t,ht,pb⟩ := cd_mul w hp.1 hb
  have nt := fun to' => ((am_zero w pb).mp to').elim hp.2.1 nb
  obtain ⟨d,y,hd,nd,de,dt,dy,ny⟩ := bpg_pick w hA hB mask nh path ht nt
  have bt : CountDvd Q e o b t := ⟨p,hp.1,aq_comm w pb (cd_axis w hb)⟩
  have db : BSpAvoid Q e o b d := fun q hq qd qb => dt q hq qd (cd_trans w qb bt)
  obtain ⟨k,hk,bd⟩ := cd_mul w hb hd
  have nk := fun ko => ((am_zero w bd).mp ko).elim nb nd
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨z,kz⟩ := src.1 k hk nk
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have xy := bsl_product w src (bk_unit w one path) fac hb nb hd nd db bd bx dy kz
  refine ⟨b,d,k,z,hb,nb,be,hd,nd,de,bd,?_,kz,fun zo => ((am_zero w xy).mp zo).elim nx ny⟩
  intro pk
  rcases count_euclid w hp hb hd bd pk with div|div
  · exact bp p hp div (cd_self w hp.1)
  exact dt p hp div ⟨b,hb,pb⟩

#print axioms bpg_pick
#print axioms bpg_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
