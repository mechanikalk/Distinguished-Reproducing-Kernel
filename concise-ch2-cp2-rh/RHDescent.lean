import RHWhole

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

/-- Strict comparison witnessed by a nonzero internal count. -/
def Smaller (Q : X → X → Prop) (e o x y : X) : Prop :=
  ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ IntrinsicSum Q x v y

/-- Induct on the bound, retaining the result for every smaller count. -/
theorem count_descent (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (S : X → Prop) (step : ∀ x, rc_count Q e o x →
      (∀ y, rc_count Q e o y → Smaller Q e o y x → S y) → S x)
    (hx : rc_count Q e o x) : S x := by
  apply step x hx
  refine rc_induct hx (fun n => ∀ y, rc_count Q e o y → Smaller Q e o y n → S y) ?_ ?_
  · rintro n no y hy ⟨v,hv,nv,yv⟩
    have sum := (ag_rows w am_refl am_refl no).mp yv
    exact (nv (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hv) sum).2).elim
  rintro a b ha ih ab y hy ⟨v,hv,nv,yv⟩
  obtain ⟨c,hc,cv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨t,yc⟩ := (an_group w).reversible.toProbeSum.total y c
  have ta := rc_injective w ((rc_add_step w cv yc).mp yv) ab am_refl
  have ya := (ag_rows w am_refl am_refl ta).mp yc
  rcases rc_cases hc with co|⟨d,hd,dc⟩
  · have same : y = a := pin (rw_exact pin (am_star_axis w (rc_self w ha)))
      ((rc_add_zero w co).mp ya)
    subst y
    exact step a ha ih
  refine ih y hy ⟨c,hc,?_,ya⟩
  intro co
  have sum := (ag_rows w am_refl am_refl co).mp dc
  exact am_one_live w (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w (count_one w)) sum).2

/-- Strict order of the products already excludes a zero multiplier. -/
theorem smaller_cancel (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hd : rc_count Q e o d)
    (dx : am_mul Q e o d x a) (dy : am_mul Q e o d y b)
    (h : Smaller Q e o a b) : Smaller Q e o x y := by
  obtain ⟨v,hv,nv,av⟩ := h
  have g := an_group w
  have zero := (g.reversible.toProbeSum.zero (ra_origin w) a).2
  rcases rc_distance w hx hy with ⟨c,hc,xc|yc⟩
  · refine ⟨c,hc,?_,xc⟩
    intro co
    have ab := am_congr w dx dy am_refl ((rc_add_zero w co).mp xc)
    exact nv (g.cancel av zero (am_rev ab))
  obtain ⟨u,du,_⟩ := am_total w (ad_axis w dx) c
  have bu := ag_distrib w yc dy du dx
  obtain ⟨t,vu⟩ := g.reversible.toProbeSum.total v u
  have to' := g.cancel (az_rotate w av vu bu) zero am_refl
  have sum := (ag_rows w am_refl am_refl to').mp vu
  exact (nv (ro_proper w (roc_nonnegative w hv)
    (roc_nonnegative w (count_mul w hd hc du)) sum).1).elim

#print axioms count_descent
#print axioms smaller_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
