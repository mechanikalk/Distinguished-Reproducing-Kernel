import RHProbeMetricBounds
import RHPointScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r : X}

/-- Interpret a real square as a scalar's diagonal. The shell radius
    fixes the nonnegative root even when the diagonal is zero. -/
theorem probe_metric_root (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (nr : ro_real_square Q e o r) :
    ∃ a, (∀ b, ro_real_square Q e o b ∧ am_mul Q e o b b r ↔ b = a) ∧
      (a = o ↔ SameRow Q r o) := by
  obtain ⟨x,xx,sq⟩ := nr
  have diag := norm_pair_axis w (p:=x) (n:=r) ⟨x,xx,sq⟩
  obtain ⟨a,na,aa,unique⟩ := shell_radius w pin diag
  have zero := norm_zero w (x:=a) (a:=r) ⟨a,ro_self w na,aa⟩
  refine ⟨a,fun b => ⟨fun h => unique b h.1 h.2,?_⟩,?_,?_⟩
  · rintro rfl
    exact ⟨na,aa⟩
  · intro eq
    exact zero.mpr (by rw [eq]; exact am_refl)
  exact fun z => pin (rw_exact pin (am_null w)) (zero.mp z)

/-- Algebraic two-point readout. With t = C² and g = S² the unit law
    is C² + S² = 1 on the compact chart and C² − S² = 1 on the ball.
    The scalar outputs are literally unique. Points are compared by rows. -/
theorem probe_metric_pairs (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sign : Bool) (x y : X) (valid : sign = false → rball Q e o x ∧ rball Q e o y) :
    ∃ q t g c s,
      (∀ u v, hs_read Q e o sign e x e y u v ↔ u = q ∧ v = t) ∧
      (∀ u v, hs_read Q e o sign e y e x u v ↔ u = q ∧ v = t) ∧
      IntrinsicSum Q q t e ∧
      (∀ b, hs_sign Q o sign q b ↔ b = g) ∧
      (∀ b, ro_real_square Q e o b ∧ am_mul Q e o b b t ↔ b = c) ∧
      (∀ b, ro_real_square Q e o b ∧ am_mul Q e o b b g ↔ b = s) ∧
      (s = o ↔ SameRow Q x y) ∧ (t = e ↔ SameRow Q x y) ∧
      (c = o ↔ hs_pair Q e o sign e x e y o) := by
  obtain ⟨q,t,g,h,qg,nt,ng,zero⟩ := probe_metric_bounds w sign x y valid
  obtain ⟨c,cc,co⟩ := probe_metric_root w pin nt
  obtain ⟨s,ss,so⟩ := probe_metric_root w pin ng
  have tq := an_swap w (hs_laws w h).1
  have qo := (hs_sign_zero w qg).symm.trans zero
  refine ⟨q,t,g,c,s,hs_exact_read_unique w pin h,hs_exact_read_unique w pin (hs_read_swap w h),
    (hs_laws w h).1,?_,cc,ss,so.trans zero,?_,co.trans (hs_incident w h)⟩
  · intro b
    refine ⟨fun hb => pin (rw_exact pin (am_star_axis w (ro_self w ng)))
      (hs_sign_unique w hb qg am_refl),?_⟩
    rintro rfl
    exact qg
  constructor
  · intro te
    apply qo.mp
    exact (an_group w).cancel tq ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2
      (by rw [te]; exact am_refl)
  exact fun same => pin (rw_exact pin am_unit) ((rc_add_zero w (qo.mpr same)).mp tq)

#print axioms probe_metric_root
#print axioms probe_metric_pairs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
