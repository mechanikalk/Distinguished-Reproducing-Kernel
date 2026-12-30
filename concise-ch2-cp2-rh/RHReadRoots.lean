import RHReadDiamond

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}

/-- With au=p and uv=N(p), the roots are p/a and a p*. Hence n
    times the reciprocal reading is the sum of their squared norms. -/
theorem read_root_sum (w : rw_marked Q e o f M D P)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n) (au : am_mul Q e o a u p)
    (uv : am_mul Q e o u v n) (ux : NormAt Q e o u x) (vy : NormAt Q e o v y)
    (xy : IntrinsicSum Q x y z) (read : ReciprocalRead Q e o a s) :
    am_mul Q e o n s z := by
  obtain ⟨b,A,B,ab,aA,bB,AB⟩ := read
  obtain ⟨q,pq,prod⟩ := id pn
  have ru := ad_axis w uv
  have nu := fun h => np ((am_zero w au).mpr (.inr h))
  have rq := am_star_axis w (am_star_rev w pq)
  have qn : NormAt Q e o q n := ⟨p,am_star_rev w pq,aq_comm w prod rq⟩
  obtain ⟨_,bp,_⟩ := am_total w (ad_axis w (am_reverse w ab)) p
  have bu := am_move w bp am_refl am_refl (reciprocal_loop w ab au bp)
  obtain ⟨i,aq,_⟩ := am_total w (ad_axis w au) q
  obtain ⟨_,ur,_⟩ := am_total w ru i
  have same := am_congr w (am_compose w (aq_comm w au ru) aq ur) prod am_refl am_refl
  have av := am_move w aq am_refl am_refl ((am_cancel w nu ur uv).mpr same)
  have rn := (norm_pair_axis w pn).1
  have nA := aq_comm w (norm_mul w aA qn av vy) rn
  have nB := aq_comm w (norm_mul w bB pn bu ux) rn
  obtain ⟨_,ns,_⟩ := am_total w rn s
  exact am_move w ns am_refl am_refl
    ((an_group w).single (ag_distrib w AB nA nB ns) (an_swap w xy))

/-- A multiplier gives an actual determinant split. The reciprocal
    sum is also the normalized discriminant measurement of this split. -/
def ReadRoots (Q : X → X → Prop) (e o p n a u : X) : Prop :=
  am_mul Q e o a u p ∧
    ∃ v l z, am_mul Q e o u v n ∧ IntrinsicSum Q u l v ∧
      SplitAt Q e o n z u v ∧ SplitEnergy Q e o n u v l ∧
      (NormAt Q e o a e ↔ am_star Q e o u v) ∧
      ∀ x y j s, NormAt Q e o u x → NormAt Q e o v y → IntrinsicSum Q x y j →
        ReciprocalRead Q e o a s → am_mul Q e o n s j

theorem read_roots (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n)
    (ru : Aligned Q e u) (au : am_mul Q e o a u p) : ReadRoots Q e o p n a u := by
  have nu := fun h => np ((am_zero w au).mpr (.inr h))
  obtain ⟨v,vu⟩ := ap_divide w ru (norm_pair_axis w pn).1 nu
  have uv := aq_comm w vu ru
  have rv := ad_axis w vu
  obtain ⟨l,ul⟩ := (an_group w).reversible.onto u v
  obtain ⟨z,_,split,_⟩ := split_shift w pin rv uv
  exact ⟨au,v,l,z,uv,ul,split,split_energy w (ro_self w (ro_diag w (norm_pair_axis w pn))) rv uv ul,
    quotient_norm w np pn au uv,fun _ _ _ _ => read_root_sum w np pn au uv⟩

/-- The action reconstructed from the removed coefficient agrees with
    the given multiplier on the entire plane, including the origin. -/
theorem read_action (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e A) (na : ¬ SameRow Q A o)
    (br : IntrinsicSum Q b r A) (ur : am_mul Q e o u r A) (au : am_mul Q e o a u p) :
    ∀ x y, DeletionAction Q e o p A b x y ↔ am_mul Q e o a x y := by
  obtain ⟨_,at',_⟩ := am_total w (ad_axis w au) A
  exact deletion_graph w ra na br (am_compose w au ur at') at'

#print axioms read_root_sum
#print axioms read_roots
#print axioms read_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
