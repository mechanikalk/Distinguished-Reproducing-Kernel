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
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- An attained squared radius exceeds this reading. -/
def InsideRadii (Q : X → X → Prop) (e o : X) (U' : X → Prop) (a : X) : Prop :=
  ∃ x r, U' x ∧ ap_value Q e o x x r ∧ ro_less Q e o a r

theorem thermal_inside_le (w : rw_marked Q e o f M D P)
    {U' : X → Prop} (ab : RadialLe Q e o a b) (hit : InsideRadii Q e o U' b) :
    InsideRadii Q e o U' a := by
  obtain ⟨x,r,ux,xx,br⟩ := hit
  exact ⟨x,r,ux,xx,thermal_le_lt w ab br⟩

/-- A strict comparison at the first image persists along the passage. -/
theorem thermal_inside_pass (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {U' V' : X → Prop} (run : PairPass Q e o K L U' V')
    (hit : InsideRadii Q e o (PairedOutputs Q e o K L U') a) :
    InsideRadii Q e o V' a := by
  refine run (fun B' => InsideRadii Q e o B' a) ?_ ?_
  · intro B' same
    obtain ⟨x,r,hx,xx,ar⟩ := hit
    exact ⟨x,r,(same x).mp hx,xx,ar⟩
  rintro A' B' ⟨x,r,ax,xx,ar⟩ same
  obtain ⟨y,s,by',yy,rs⟩ := thermal_pass_radii w kc (thermal_pass_step same) x r ax xx
  exact ⟨y,s,by',yy,ro_trans w ar rs⟩

/-- In a nonempty returning collection, every recovered count
    is exceeded. Each increment comes from the diagonal itself. -/
theorem thermal_inside_count (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {U' : X → Prop} (loop : PairPass Q e o K L U' U') (ux : U' x)
    (cn : rc_count Q e o n) : InsideRadii Q e o U' n := by
  refine rc_induct cn (InsideRadii Q e o U') ?_ ?_
  · intro i iz
    obtain ⟨r,xx,_⟩ := ap_total w x x
    obtain ⟨y,s,uy,yy,rs⟩ := thermal_pass_radii w kc loop x r ux xx
    have zr : RadialLe Q e o o r :=
      ⟨r,ro_diag w xx,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
    exact ⟨y,s,uy,yy,ro_lt_rows w (thermal_le_lt w zr rs) (am_rev iz) am_refl⟩
  rintro i j _ ⟨y,r,uy,yy,ir⟩ ij
  obtain ⟨d,yd,_⟩ := (compact_entries w kc).2.2 y
  obtain ⟨h,hy,_,hh,hc⟩ := (hs_compact w).mp ((kc _ _ _).mp yd)
  have er := (shell_equations (m:=o) w yy).1.mp hy
  obtain ⟨s,g,dd,_,hg,ng,_⟩ := thermal_radius_step w yy er hh hc
  exact thermal_inside_pass w kc loop
    ⟨d,s,.inl ⟨y,y,uy,uy,yd⟩,dd,thermal_strict_weak w
      ((thermal_translate w (an_swap w ij) er).mp ir) ⟨g,ng,hg⟩⟩

#print axioms InsideRadii
#print axioms thermal_inside_le
#print axioms thermal_inside_pass
#print axioms thermal_inside_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
