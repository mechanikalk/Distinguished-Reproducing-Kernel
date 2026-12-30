import OPCompletion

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

/-- The complement alone determines the common divisor of twice the
    input and its divisor sum, the remaining factor of the sum and
    the resulting candidate endpoint. All three are unique up to rows. -/
theorem op_reduced (w : rw_marked Q e o f M D P) (base : DivisorRead Q e o m j u)
    (mm : IntrinsicSum Q m m z) :
    ∃ v a n, CountGCD Q e o z u v ∧ rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
      am_mul Q e o a v u ∧ am_mul Q e o a m n ∧
      ∀ w' b r, CountGCD Q e o z u w' → rc_count Q e o b →
        am_mul Q e o b w' u → am_mul Q e o b m r →
        SameRow Q w' v ∧ SameRow Q b a ∧ SameRow Q r n := by
  have hm := (count_read_counts w base.2).1
  have hu := (count_read_counts w base.2).2.2
  have nu := (divisor_prefix_live w hm base.2 base.1).2
  obtain ⟨v,gcd⟩ := count_gcd w (count_add w hm hm mm) hu
  obtain ⟨a,ha,va⟩ := gcd.2.2.1
  have nv : ¬ SameRow Q v o := fun vo => nu ((am_zero w va).mpr (.inl vo))
  have na : ¬ SameRow Q a o := fun ao => nu ((am_zero w va).mpr (.inr ao))
  obtain ⟨n,_,am⟩ := cd_mul w ha hm
  refine ⟨v,a,n,gcd,ha,na,aq_comm w va (cd_axis w ha),am,?_⟩
  intro w' b r other _ bw bm
  have wv := count_gcd_unique w other gcd
  have vb := am_move w (aq_comm w bw (cd_axis w other.1)) wv am_refl am_refl
  have ba := (am_cancel w nv vb va).mpr am_refl
  exact ⟨wv,ba,am_congr w bm am ba am_refl⟩

#print axioms op_reduced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
