import ReturnHalfReply


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The existence condition on a bare incidence can be tested
    with just the two unit columns of any native solution. -/
theorem hr_return_iff (h : rf_solution Q e K L) (law : rf_law (Links K) e o)
    (s : Start (Links K) e f o) (uniq : Range.Unique K) :
    hr_return K L e o ↔ hr_incident Q := by
  have u : cx_frame K e (Links K) e f o := ⟨law,s,Eq,bridge_identity _,rfl⟩
  have sep := (hr_frame h u).mp uniq
  have bound := (hr_finite_iff law s).mp sep
  have one := hr_single_of law s (hr_bound_excludes s bound)
  apply Iff.trans _ (hr_hit_iff h uniq).symm
  constructor
  · intro full
    apply (hr_dy_frame h u).mpr
    apply (dy_chain_iff law s).mpr
    intro W path
    have chain := dy_path_chain s path
    have live : ∀ a b, (∃ n, W n a b) → NormLess (Links K) e a b := by
      rintro a b ⟨_,ab⟩
      exact (dy_valid s path ab).2.2
    obtain ⟨c,_,_,_,_,mc⟩ := full _ chain (hr_local_of h law s bound chain live)
    refine ⟨c,fun n a b ab => mc a b ⟨n,ab⟩,?_⟩
    intro t ht
    exact one _ chain t c (fun a b ⟨n,ab⟩ => ht n a b ab) mc
  intro test D chain _
  obtain ⟨c,m,_⟩ := (hr_dy_frame h u).mp test D chain
  have le := norm_test s.1.spine s.from_contact
  obtain ⟨oc,ce⟩ := m o e chain.1
  have cap := (lub_cap_iff law s).mpr ⟨hr_member s ⟨oc,ce⟩,(le _ _).mp oc,(le _ _).mp ce⟩
  obtain ⟨⟨x,k⟩,y,l⟩ := lim_labels h ((dy_reduction h).mp test) s.1.spine.origin cap
  exact ⟨c,x,y,k,l,m⟩

/-- Once the first table satisfies both properties, the second passes
    both exactly when the full signed comparison tables match. -/
theorem hr_class (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (hit : hr_incident Q) (uniq : Range.Unique K) :
    (hr_incident R ∧ Range.Unique C) ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i) := by
  obtain ⟨test,lp⟩ := (hr_logic h).mp ⟨hit,uniq⟩
  exact (hr_logic j).trans (Iff.trans ⟨And.left,fun a => ⟨a,lp⟩⟩ (dy_tables h j test))

theorem hr_joint_iff (h : rf_solution Q e K L) (r : ReturnsAt K e f o)
    (law : rf_law (Links K) e o) (s : Start (Links K) e f o) :
    (hr_return K L e o ∧ rg_decays K e f 3 2) ↔ (dy_incidence Q ∧ hr_lpo) := by
  have cool := (hr_thermal_iff law s r).trans (hr_fixed_iff law s r).symm
  apply Iff.trans _ (hr_logic h)
  constructor
  · rintro ⟨t,b⟩
    have u := cool.mp b
    exact ⟨(hr_return_iff h law s u).mp t,u⟩
  rintro ⟨t,u⟩
  exact ⟨(hr_return_iff h law s u).mpr t,cool.mpr u⟩

#print axioms hr_return_iff
#print axioms hr_class
#print axioms hr_joint_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
