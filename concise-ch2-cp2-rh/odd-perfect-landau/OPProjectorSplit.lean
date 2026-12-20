import OPProjectorGCD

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

/-- The one power is idempotent at every norm. Its two successive
    greatest common divisors give either the trivial split or the
    unique large prime and the entire complementary factor. -/
theorem op_projector_split (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (hu : rc_count Q e o u) (ue : IntrinsicSum Q u e v) (vv : am_mul Q e o v v z) :
    CongruentCount Q e o n z v ∧ ∃ p q, am_mul Q e o p q n ∧
      CountGCD Q e o u n p ∧ CountGCD Q e o v n q ∧
      ((SameRow Q p e ∧ SameRow Q q n) ∨
        (CountPrime Q e o p ∧ Smaller Q e o m p ∧ Within Q e o q x)) := by
  have hc := count_mul w hx hx xx
  have nn := roc_live w hc ce
  rcases op_projector_pieces w proj hx nx xm xx ce with nv|⟨p,q,hp,mp,hq,pq,qx,qv,ve⟩
  · obtain ⟨idemp,gu,gv⟩ := op_projector_gcd w hu ue (count_one w) (am_one_live w)
      (rc_succ hc ce) nn am_one_left ⟨u,hu,am_one_left⟩ nv vv
    exact ⟨idemp,e,n,am_one_left,gu,gv,.inl ⟨am_refl,am_refl⟩⟩
  have nq : ¬ SameRow Q q o := fun qo => nn ((am_zero w pq).mpr (.inr qo))
  have pu := residue_gap_dvd w hp.1 hu (an_swap w ue) (residue_symm ve)
  obtain ⟨idemp,gu,gv⟩ := op_projector_gcd w hu ue hp.1 hp.2.1 hq nq pq pu qv vv
  exact ⟨idemp,p,q,pq,gu,gv,.inr ⟨hp,mp,qx⟩⟩

#print axioms op_projector_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
