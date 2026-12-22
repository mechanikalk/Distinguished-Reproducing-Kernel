import OPForkStep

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


/-- The empty product has one root below it, namely zero. -/
theorem op_fork_one (w : rw_marked Q e o f M D P)
    (me : SameRow Q m e) (ie : SameRow Q i e) :
    OPRowProduct Q e o (OPForkRoot Q e o m) i o := by
  have zero : rc_count Q e o o := rc_null am_refl
  have ox : IntrinsicSum Q o e m := an_swap w ((rc_add_zero w am_refl).mpr (am_rev me))
  have root : OPForkRoot Q e o m o :=
    ⟨zero,⟨e,count_one w,am_one_live w,ox⟩,o,e,am_zero_right w (cd_axis w zero),
      an_swap w ((rc_add_zero w am_refl).mpr am_refl),cd_move w (cd_self w (count_one w)) (am_rev me) am_refl⟩
  have blank : OPRowProduct Q e o (fun _ => False) o e :=
    fun _ start _ => start _ _ _ (fun _ h => h) am_refl am_refl
  refine op_row_push zero root ?_ blank
    (an_swap w ((rc_add_zero w am_refl).mpr (am_rev ie))) (am_one_right w (cd_axis w zero))
  intro x
  refine ⟨fun h => h.elim,?_⟩
  rintro ⟨rx,nx⟩
  obtain ⟨j,hj,je⟩ := (rc_cases rx.1).resolve_left nx
  exact read_no_back w rx.2.1 ⟨j,hj,(ag_rows w (am_rev me) am_refl am_refl).mp (an_swap w je)⟩

/-- The predicate in this product includes every root below the
    modulus. Each new prime doubles the number of rows. -/
theorem op_fork_count {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h m)
    (all : ∀ p, S p → CountPrime Q e o p ∧ (¬ CountDvd Q e o d p) ∧ TurnRoot Q e o p)
    (pow : rpow_at Q e o d h i) :
    ∃ u, OPRowProduct Q e o (OPForkRoot Q e o m) i u := by
  have hd := rc_succ (count_one w) two
  refine op_row_induct prod (fun U j x =>
    (∀ p, U p → CountPrime Q e o p ∧ (¬ CountDvd Q e o d p) ∧ TurnRoot Q e o p) →
    ∀ i, rpow_at Q e o d j i → ∃ u, OPRowProduct Q e o (OPForkRoot Q e o x) i u)
    ?_ ?_ all i pow
  · intro U j x _ jo xe _ y dy
    exact ⟨o,op_fork_one w xe ((rpow_zero_iff w (cd_axis w hd) jo).mp dy)⟩
  intro U V p j k x z up hp drop rest ih jk px primes y dy
  obtain ⟨prime,odd,root⟩ := primes p up
  have sub := fun q vq => primes q ((drop q).mp vq).1
  have hx := (op_row_counts w rest).2
  have nx := op_delete_live w rest (fun q hit => (sub q hit).1.2.1)
  have miss := op_crowd_miss w rest prime (fun q hit => ⟨(sub q hit).1,((drop q).mp hit).2⟩)
  have cop := op_image_coprime w hp ((count_image_prime w hp prime.2.1).mp prime) miss
  have step := op_fork_step w two hx nx prime odd root (aq_comm w px (cd_axis w hx)) cop
  obtain ⟨a,_,da,_⟩ := rpow_total w (cd_axis w hd) (op_row_counts w rest).1
  obtain ⟨v,old⟩ := ih sub a da
  exact op_fork_double w old (fun _ r => r.1) step ((ri_double w two).mp ((rpow_step w da jk).mp dy))

#print axioms op_fork_one
#print axioms op_fork_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
