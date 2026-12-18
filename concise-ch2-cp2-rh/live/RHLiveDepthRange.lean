import RHPolarContrast
import RHPointScale
import RHBallRange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y c d : X}

/-- The radial coordinate is the positive amplitude C against the origin
    in the ball form. At the origin the coordinate is one. -/
theorem live_depth_origin (w : rw_marked Q e o f M D P) :
    rball Q e o o ∧ Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) o o e := by
  have diag := (radial_origin w false o).1
  exact ⟨(hs_ball w diag).mpr (ro_unit w),
    (polar_contrast_origin w diag (ro_unit w) am_one_left am_one_left).1⟩

theorem live_depth_scale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (bx : rball Q e o x) :
    ∃ c, (∀ a, Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x o a ↔ a = c) ∧
      ro_positive Q e o c ∧
      ∃ q t, hs_read Q e o false e x e o q t ∧ am_mul Q e o c c t := by
  obtain ⟨d,diag⟩ := hs_total w false am_unit am_unit x x
  obtain ⟨q,t,h,_⟩ := hs_affine_ball w bx (live_depth_origin w).1
  obtain ⟨c,pc,cc,td,_⟩ := polar_contrast_scale w pin h diag ((hs_ball w diag).mp bx)
  have amp := (polar_contrast_origin w diag pc cc td).1
  refine ⟨c,?_,pc,q,t,h,cc⟩
  intro a
  exact ⟨fun ha => amplitude_unique (K:=fun i j => hs_pair Q e o false e i e j)
    w pin (fun _ _ _ _ => hs_unique w) ha amp,
    fun eq => eq.symm ▸ amp⟩

theorem live_depth_data (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (bx : rball Q e o x)
    (xc : Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x o c) :
    ro_positive Q e o c ∧
      ∃ q t, hs_read Q e o false e x e o q t ∧ am_mul Q e o c c t := by
  obtain ⟨a,unique,h⟩ := live_depth_scale w pin bx
  exact ((unique c).mp xc).symm ▸ h

/-- If t = 1 + g and u = 1 + h are actual squared readings, then
    tu = 1 + (g + th) is attained on the ball. The output point can
    vary with direction. Its radial coordinate is uniquely C₁C₂. -/
theorem live_depth_product (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (bx : rball Q e o x) (by' : rball Q e o y)
    (xc : Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x o c)
    (yd : Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) y o d) :
    ∃ z k, rball Q e o z ∧ Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) z o k ∧
      ∀ b, am_mul Q e o c d b ↔ b = k := by
  obtain ⟨pc,_,t,xt,cc⟩ := live_depth_data w pin bx xc
  obtain ⟨pd,_,u,yu,dd⟩ := live_depth_data w pin by' yd
  have bo := (live_depth_origin w).1
  obtain ⟨g,eg,ng,_⟩ := ball_minimum w bx bo xt
  obtain ⟨h,eh,nh,_⟩ := ball_minimum w by' bo yu
  have nt := (ro_times w pc pc cc).1
  have rt := am_star_axis w (ro_self w nt)
  obtain ⟨l,th,_⟩ := am_total w rt h
  obtain ⟨v,tu,_⟩ := am_total w rt u
  obtain ⟨m,gl⟩ := (an_group w).reversible.toProbeSum.total g l
  have em := az_rotate w eg gl (ag_distrib w eh (am_one_right w rt) th tu)
  obtain ⟨z,_,_,bz,oz⟩ := (ball_range w (t:=v)).mp
    ⟨m,em,ro_add w ng (ro_product w nt nh th) gl⟩
  obtain ⟨k,cd,unique⟩ := am_total w (ad_axis w cc) d
  obtain ⟨a,diag⟩ := hs_total w false am_unit am_unit z z
  have kk := aq_quad w cc dd cd cd tu
  have pk := ro_times w pc pd cd
  have va := radial_inverse w diag (hs_read_swap w oz)
  refine ⟨z,k,bz,(polar_contrast_origin w diag pk kk va).1,?_⟩
  intro b
  exact ⟨fun h => pin (rw_exact pin (ad_axis w kk)) (unique b h),fun eq => eq.symm ▸ cd⟩

#print axioms live_depth_origin
#print axioms live_depth_scale
#print axioms live_depth_data
#print axioms live_depth_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
