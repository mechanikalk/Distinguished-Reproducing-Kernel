import ReturnGrowDilateExact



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

/-- Every mark supporting simultaneous return along the same ray is
    reached by a paired action whose two components coincide. -/
theorem gr_dilate_axis_orbit (h : ex_joint Q e o M) (r : Radial Q e a) :
    (∃ b N, ex_joint Q a b N) ↔ ∃ U, sc_pair Q U U ∧ U e a := by
  constructor
  · rintro ⟨b,N,j⟩
    have live := ex_live_e h.1 (ex_shift_of h.2.1)
    have ao : a≠o := fun eq => ex_live_e j.1 (ex_shift_of j.2.1)
      (eq.symm ▸ (ex_projections h).1)
    obtain ⟨⟨U,V,d,ea⟩,_⟩ := (ge_target live h.2.2.1 r).resolve_left ao
    have g := gr_dilate_bridge h d ea (gr_dilate_match h d ea j)
    exact ⟨U,⟨d.1,d.1,g.edge⟩,ea⟩
  rintro ⟨U,d,ea⟩
  exact (gr_dilate_exact h d ea).1.mpr ea

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}
variable {N' : Y → Y → Prop}

theorem gr_dilate_post {D : Y → Y → Prop} (g : Bridge Q R G) (d : Bridge R R D) :
    Bridge Q R (fun x t => ∃ y, G x y ∧ D y t) := by
  let H := fun x t => ∃ y, G x y ∧ D y t
  have b : Bridge Q R H := by
    constructor
    · intro x
      obtain ⟨y,xy⟩ := g.left x
      obtain ⟨u,yu⟩ := d.left y
      exact ⟨u,y,xy,yu⟩
    · intro u
      obtain ⟨y,yu⟩ := d.right u
      obtain ⟨x,xy⟩ := g.right y
      exact ⟨x,y,xy,yu⟩
    rintro _ _ _ _ ⟨_,xy,yu⟩ ⟨_,kl,lt⟩
    exact (g.edge xy kl).trans (d.edge yu lt)
  exact b

/-- A correspondence of unmarked incidence relations can always be
    followed by a symmetry of the target matching the units. -/
theorem gr_dilate_align (h : ex_joint Q e o M) (j : ex_joint R E O N')
    (g : Bridge Q R G) {v : Y} (ev : G e v) :
    ∃ D, Bridge R R D ∧ D v E := by
  obtain ⟨z,_,_,neq,_⟩ := ex_projections j
  have live := ex_live_e j.1 (ex_shift_of j.2.1)
  have nv : ¬ Origin R v :=
    fun k => ex_live_e h.1 (ex_shift_of h.2.1) ((g.origin ev).mpr k)
  obtain ⟨a,D,d,va,al,_⟩ := j.2.2.2 v
  have ra := ge_aligned live neq j.2.2.1 al
  have ao : a≠O := fun eq => nv ((d.origin va).mpr (eq.symm ▸ z))
  obtain ⟨⟨U,V,m,ea⟩,_⟩ := (ge_target live j.2.2.1 ra).resolve_left ao
  have pin : DistinctAxis R E := (ir_iff.mp (ex_reconstruct j)).1
  have pin' : DistinctAxis R a := fun r row => pin ((gr_dilate_ray j m ea _).mp r) row
  let H := fun x t => ∃ y, G x y ∧ D y t
  have b : Bridge Q R H := gr_dilate_post g d
  obtain ⟨w,ow⟩ := b.left o
  have q := ex_transport h b (show H e a from ⟨v,ev,va⟩) ow pin'
  have u := gr_dilate_bridge j m ea (gr_dilate_match j m ea q)
  exact ⟨_,bridge_chain d u.flip,a,va,ea⟩

/-- On the original set of point names the admissible marks are
    exactly the orbit of the unit restricted to axes without duplicate names. -/
theorem gr_dilate_orbit (h : ex_joint Q e o M) (a : X) :
    (∃ b N, ex_joint Q a b N) ↔ DistinctAxis Q a ∧ ∃ D, Bridge Q Q D ∧ D e a := by
  constructor
  · rintro ⟨b,N,j⟩
    exact ⟨(ir_iff.mp (ex_reconstruct j)).1,
      gr_dilate_align h j (bridge_identity Q) (show e=e from rfl)⟩
  rintro ⟨s,D,d,ea⟩
  obtain ⟨b,ob⟩ := d.left o
  exact ⟨_,_,ex_transport h d ea ob s⟩

#print axioms gr_dilate_axis_orbit
#print axioms gr_dilate_post
#print axioms gr_dilate_align
#print axioms gr_dilate_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
