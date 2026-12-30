import RHCommutePaths
import RHCoreStep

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

variable {A B C : (X × X) × X × X}

/-- State ((P,H),V,W) starts at ((1,0),0,1). Each step shifts W to
    V and multiplies W by t. This handles t=0 without cancellation. -/
def CoreUpdate (Q : X → X → Prop) (e o t n : X) (A B : (X × X) × X × X) : Prop :=
  Channel Q e o t n A.1 B.1 ∧ B.2.1 = A.2.2 ∧ am_mul Q e o t A.2.2 B.2.2

def CoreAxes (Q : X → X → Prop) (e : X) (A : (X × X) × X × X) : Prop :=
  (Aligned Q e A.1.1 ∧ Aligned Q e A.1.2) ∧ Aligned Q e A.2.1 ∧ Aligned Q e A.2.2

def CorePath (Q : X → X → Prop) (e o i t x : X) (A : (X × X) × X × X) : Prop :=
  NormPath Q e o i (CoreUpdate Q e o t) ((e,o),o,e) x A

def CoreValue (Q : X → X → Prop) (A : (X × X) × X × X) (u : X) : Prop :=
  ∃ x, IntrinsicSum Q A.1.1 A.2.1 x ∧ IntrinsicSum Q u A.1.2 x

theorem core_axes (w : rw_marked Q e o f M D P) (rt : Aligned Q e t)
    (rn : Aligned Q e n) (ra : CoreAxes Q e A) (step : CoreUpdate Q e o t n A B) :
    CoreAxes Q e B :=
  ⟨channel_axis w rt rn ra.1 step.1,step.2.1.symm ▸ ra.2.2,am_closed w step.2.2 ra.2.2⟩

theorem core_initial (w : rw_marked Q e o f M D P) : CoreAxes Q e ((e,o),o,e) :=
  ⟨⟨am_unit,am_null w⟩,am_null w,am_unit⟩

theorem core_update_total (w : rw_marked Q e o f M D P) (rt : Aligned Q e t)
    (rn : Aligned Q e n) (A : (X × X) × X × X) : ∃ B, CoreUpdate Q e o t n A B := by
  obtain ⟨b,step⟩ := channel_total w rt rn A.1
  obtain ⟨l,tl,_⟩ := am_total w rt A.2.2
  exact ⟨(b,A.2.2,l),step,rfl,tl⟩

theorem core_path_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (rt : Aligned Q e t)
    (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o) :
    ∃ A, CorePath Q e o i t x A :=
  norm_path_total w pin hi (CoreAxes Q e) (core_initial w) (fun _ _ _ => core_axes w rt)
    (fun _ a rn _ => core_update_total w rt rn a) hx nx

theorem core_path_axes (w : rw_marked Q e o f M D P) (rt : Aligned Q e t)
    (path : CorePath Q e o i t x A) : CoreAxes Q e A :=
  norm_path_invariant w (CoreAxes Q e) (core_initial w) (fun _ _ _ => core_axes w rt) path

theorem core_path_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (rt : Aligned Q e t) (left : CorePath Q e o i t x A)
    (right : CorePath Q e o i t y B) (xy : Associate Q e o i x y) : A=B := by
  refine norm_path_unique w pin hi (CoreAxes Q e) (core_initial w) (fun _ _ _ => core_axes w rt)
    ?_ ?_ left right xy
  · intro n a b c rn ra first second
    have rc := core_axes w rt rn ra second
    exact channel_pair (channel_single w pin rt rn ra.1 first.1 second.1)
      (channel_pair (first.2.1.trans second.2.1.symm) (pin (rw_exact pin rc.2.2)
        (am_congr w first.2.2 second.2.2 am_refl am_refl)))
  intro n m a b c rn rm ra first second
  obtain ⟨d,ad,dc⟩ := channel_swap w pin rt rn rm ra.1 first.1 second.1
  exact ⟨(d,b.2),⟨ad,first.2⟩,dc,second.2⟩

theorem core_value_total (w : rw_marked Q e o f M D P) (A : (X × X) × X × X) :
    ∃ u, CoreValue Q A u := by
  obtain ⟨b,pv⟩ := (an_group w).reversible.toProbeSum.total A.1.1 A.2.1
  obtain ⟨u,hu⟩ := (an_group w).reversible.onto A.1.2 b
  exact ⟨u,b,pv,an_swap w hu⟩

theorem core_value_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ra : CoreAxes Q e A) (first : CoreValue Q A u) (second : CoreValue Q A v) : u=v := by
  obtain ⟨_,pv,uh⟩ := first
  obtain ⟨_,pv',vh⟩ := second
  exact pin (rw_exact pin (az_diff_axis w ra.1.2 (an_sum_axis w ra.1.1 ra.2.1 pv') (an_swap w vh)))
    ((an_group w).cancel (an_swap w uh) (an_swap w vh) ((an_group w).single pv pv'))

#print axioms core_axes
#print axioms core_initial
#print axioms core_update_total
#print axioms core_path_total
#print axioms core_path_axes
#print axioms core_path_unique
#print axioms core_value_total
#print axioms core_value_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
