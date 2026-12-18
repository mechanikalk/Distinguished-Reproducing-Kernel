import RHLinearStep
import RHLoopEnergy
import RHCommutator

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

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- Apply a column combination to the same reading at every step.
    An existing energy balance can be used as the initial balance. -/
theorem repeat_energy (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : Columns Q e o S K L z x u h v g)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (sum : IntrinsicSum Q a b c) (init : Energy Q e o z a c) :
    ∃ r s, Combination Q e o a b u v r ∧ Combination Q e o a b h g s ∧ Energy Q e o z r s := by
  refine path (fun _ u h v g => ∃ r s, Combination Q e o a b u v r ∧
    Combination Q e o a b h g s ∧ Energy Q e o z r s) ?_ ?_
  · obtain ⟨one,two⟩ := combine_start w ra rb sum
    exact ⟨a,c,one,two,init⟩
  rintro _ _ _ _ _ _ _ y j v k ⟨r,s,cu,ch,bal⟩ edge one two
  obtain ⟨p,cy⟩ := combine_total w ra rb y v
  obtain ⟨q,cj⟩ := combine_total w ra rb j k
  exact ⟨p,q,cy,cj,norm_energy w rz (edge_positive w pin hi eq k' l' edge)
    (combine_step w one two cu ch cy cj) bal⟩

/-- At zero trace, the second pass returns the column (0,1) to (0,-d).
    The two cancellations use the trace and the oriented area respectively. -/
theorem double_column (w : rw_marked Q e o f M D P)
    (rv : Aligned Q e v) (neg : IntrinsicSum Q u b o)
    (area : Area Q e o u h v g d) (cu : Combination Q e o v b u v r)
    (ch : Combination Q e o v b h g s) :
    SameRow Q r o ∧ IntrinsicSum Q d s o := by
  obtain ⟨_,_,vu,bv,first⟩ := cu
  obtain ⟨_,_,vh,bg,second⟩ := ch
  obtain ⟨_,_,ug,vh',old⟩ := area
  have zero := ag_distrib w neg vu (aq_comm w bv rv) (am_zero_right w rv)
  have gone := ad_right w (an_group w) neg ug bg am_zero_left
  have join := (ag_rows w (am_congr w vh vh' am_refl am_refl) am_refl am_refl).mp second
  exact ⟨(an_group w).single first zero,az_rotate w (an_swap w old) join gone⟩

/-- The two traversals occur in the same two columns. No second sequence
    of denominators, eigenvector, or square root of the norm is needed. -/
theorem trace_balance (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : PathTrace Q e o S K L z x o) :
    ∃ d r s, NormAt Q e o x d ∧ SameRow Q r o ∧ IntrinsicSum Q d s o ∧ Energy Q e o z r s := by
  obtain ⟨u,h,v,g,col,a,ag,oa⟩ := path
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have au := group.cancel oa (zero u).1 am_refl
  have ug := (ag_rows w au am_refl am_refl).mp ag
  rcases strip_first w pin col with ⟨_,hu,_,hv,hg⟩|tail
  · subst u v g
    exact (am_one_live w (ro_proper w (ro_unit w).1 (ro_unit w).1 ug).1).elim
  obtain ⟨_,_,ru,_,rv,_,d,xd,area⟩ := columns_area w pin hi eq k' l' col
  obtain ⟨b,ub⟩ := group.reversible.onto u o
  have vb := defect_assoc w (an_swap w ug) ub (zero g).2
  have init := second_energy w pin hi eq k' l' rz tail
  obtain ⟨r,s,cu,ch,bal⟩ := repeat_energy w pin hi eq k' l' rz col rv
    (az_diff_axis w ru (am_null w) ub) vb init
  obtain ⟨ro,ds⟩ := double_column w rv ub area cu ch
  exact ⟨d,r,s,xd,ro,ds,bal⟩

theorem trace_energy (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : PathTrace Q e o S K L z b o) :
    am_star Q e o z z ∧ ¬ ro_real_square Q e o z := by
  obtain ⟨_,_,_,_,closed,_,bal⟩ := trace_balance w pin hi eq k' l' rz path
  exact energy_close w rz bal closed

theorem trace_line (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (path : PathTrace Q e o S K L z b o) :
    (¬ am_star Q e o s s) ∧ Critical Q e o s := by
  obtain ⟨t,_,_,_,st,prod,neg,twice,four⟩ := id cs
  obtain ⟨d,diff⟩ := (an_group w).reversible.onto t s
  have dd := shift_square w st prod neg twice four shift diff
  exact (shift_iff w pin cs shift).mp
    (trace_energy w pin hi eq k' l' (am_closed w dd (ad_axis w dd)) path)

#print axioms repeat_energy
#print axioms double_column
#print axioms trace_balance
#print axioms trace_energy
#print axioms trace_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
