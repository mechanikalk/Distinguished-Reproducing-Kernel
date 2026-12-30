import RHTraceSeparate
import RHRealPart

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

variable {H : X → X → Prop}

/-- Compare the real traces at a point and at its quarter-turn with
    those of a candidate scalar against the unit. -/
def MeasuredPair (Q : X → X → Prop) (e o : X) (H : X → X → Prop) (p q a : X) : Prop :=
  Aligned Q e a ∧ ∃ x y c d, H p x ∧ H a y ∧ RealTrace Q e o p q c ∧
    RealTrace Q e o a e c ∧ RealTrace Q e o x q d ∧ RealTrace Q e o y e d

/-- Both real traces together recover the original pairing. -/
theorem measured_pair (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) : MeasuredPair Q e o H p q a ↔ ap_value Q e o p q a := by
  obtain ⟨i,hi,_,move,act⟩ := root_data w h
  constructor
  · rintro ⟨ra,x,y,c,d,px,ay,pc,ac,xd,yd⟩
    obtain ⟨b,pq,_⟩ := ap_total w p q
    obtain ⟨t,it,_⟩ := am_total w (turn_axis w hi) b
    have xq := ap_linear w pq (act px) it
    have ae := ap_scalar w ra
    have ye := ap_scalar w (am_closed w (act ay) ra)
    obtain ⟨u,_,bu,_,_⟩ := am_star_total w pq.1
    obtain ⟨v,_,av,_,_⟩ := am_star_total w ra
    obtain ⟨r,_,tr,_,_⟩ := am_star_total w xq.1
    obtain ⟨s,_,ys,_,_⟩ := am_star_total w ye.1
    have ba := trace_separate w hi bu av it (act ay) tr ys
      ((real_trace_iff w pin pq (ap_swap w pq bu)).mp pc)
      ((real_trace_iff w pin ae (ap_swap w ae av)).mp ac)
      ((real_trace_iff w pin xq (ap_swap w xq tr)).mp xd)
      ((real_trace_iff w pin ye (ap_swap w ye ys)).mp yd)
    exact ap_compat w pq am_refl am_refl ba
  intro pq
  obtain ⟨x,px⟩ := move p
  obtain ⟨y,ay⟩ := move a
  have xq := ap_linear w pq (act px) (act ay)
  have ae := ap_scalar w pq.1
  have ye := ap_scalar w xq.1
  obtain ⟨u,_,au,_,_⟩ := am_star_total w pq.1
  obtain ⟨v,_,yv,_,_⟩ := am_star_total w xq.1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,ac⟩ := plus a u
  obtain ⟨d,yd⟩ := plus y v
  exact ⟨pq.1,x,y,c,d,px,ay,(real_trace_iff w pin pq (ap_swap w pq au)).mpr ac,
    (real_trace_iff w pin ae (ap_swap w ae au)).mpr ac,
    (real_trace_iff w pin xq (ap_swap w xq yv)).mpr yd,
    (real_trace_iff w pin ye (ap_swap w ye yv)).mpr yd⟩

theorem measured_star (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) :
    am_star Q e o a b ↔ MeasuredPair Q e o H a e a ∧ MeasuredPair Q e o H e a b := by
  apply (hs_pair_star w am_refl).trans
  exact ⟨fun p => ⟨(measured_pair w pin h).mpr p.1,(measured_pair w pin h).mpr p.2⟩,
    fun p => ⟨(measured_pair w pin h).mp p.1,(measured_pair w pin h).mp p.2⟩⟩

theorem measured_action (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) :
    am_mul Q e o a x y ↔ MeasuredPair Q e o H a e a ∧
      ∀ t, ∃ b d c, MeasuredPair Q e o H x t b ∧ MeasuredPair Q e o H e b d ∧
        MeasuredPair Q e o H a d c ∧ MeasuredPair Q e o H y t c :=
  hs_pair_action w am_refl (H := MeasuredPair Q e o H)
    (fun _ _ _ => (measured_pair w pin h).symm)

#print axioms MeasuredPair
#print axioms measured_pair
#print axioms measured_star
#print axioms measured_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
