import ThermalPassGrowth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f x b m : X}

/-- A positive passage reaches at least the squared radius of the
    first compact diagonal. The next diagonal then exceeds the first
    by at least the recovered unit, for any starting collection. -/
theorem thermal_return_advance (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {U' V' : X → Prop} (run : PairPass Q e o K L U' V')
    (hx : U' x) (xb : K x x b) (bb : ap_value Q e o b b m) :
    ∃ y a, V' y ∧ ap_value Q e o y y a ∧ RadialLe Q e o m a ∧
      ∀ z n, K y y z → ap_value Q e o z z n →
        ∃ h, IntrinsicSum Q m e h ∧ RadialLe Q e o h n := by
  have reached : ∃ y a, V' y ∧ ap_value Q e o y y a ∧ RadialLe Q e o m a := by
    refine run (fun B' => ∃ y a, B' y ∧ ap_value Q e o y y a ∧ RadialLe Q e o m a) ?_ ?_
    · intro B' same
      exact ⟨b,m,(same b).mp (.inl ⟨x,x,hx,hx,xb⟩),bb,thermal_le_same w am_refl⟩
    rintro A' B' ⟨y,a,ay,yy,ma⟩ same
    obtain ⟨z,t,bz,zz,g,pg,ag⟩ := thermal_pass_radii w kc (thermal_pass_step same) y a ay yy
    exact ⟨z,t,bz,zz,thermal_le_trans w ma ⟨g,pg.1,ag⟩⟩
  obtain ⟨y,a,vy,yy,ma⟩ := reached
  refine ⟨y,a,vy,yy,ma,?_⟩
  intro z n yz zz
  obtain ⟨_,hy,_,hh,hc⟩ := (hs_compact w).mp ((kc _ _ _).mp yz)
  have ea := (shell_equations (m:=o) w yy).1.mp hy
  obtain ⟨_,g,diag,_,hg,ng,_⟩ := thermal_radius_step w yy ea hh hc
  obtain ⟨h,me⟩ := (an_group w).reversible.toProbeSum.total m e
  have step := thermal_le_add w ma (thermal_le_same w am_refl) me (an_swap w ea)
  exact ⟨h,me,thermal_le_trans w step
    ⟨g,ng,(ag_rows w am_refl am_refl (ap_unique w diag zz)).mp hg⟩⟩

#print axioms thermal_return_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
