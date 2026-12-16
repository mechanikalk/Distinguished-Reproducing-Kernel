import RelationalPatch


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

local notation "L" => Links K

theorem rl_move_read (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (p : SameProbes L x a y k) (q : Same L k y w) : rl_seen L x a w k := by
  intro M N m
  apply (rl_probes p (rl_lift g part m)).trans
  constructor
  · rintro ⟨j,ej,h⟩
    exact ⟨j,ej,(total_on_line q (m.1.aligned ej)).mp h⟩
  rintro ⟨j,ej,h⟩
  exact ⟨j,ej,(total_on_line q (m.1.aligned ej)).mpr h⟩

theorem rl_local_row (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (test : rl_patch L e f) (ex : L e x) (ey : L e y)
    (sx : Same L e x y) (sy : Same L f x y) : SameRow L x y := by
  obtain ⟨a,b,h⟩ := test y ey
  obtain ⟨p,u,v,back⟩ := (h y (.inl ey)).1
  exact back x ex (rl_move_read g part u (flip sx)) (rl_move_read g part v (flip sy))

theorem rl_from_zero (ax : AxisOrbit K e o)
    (sl : Generation.Parallel L M) (oe : M o e) (aa : Aligned L e a) :
    ∃ T, Generation.Parallel L T ∧ T o a := by
  rcases ax.1 a aa with eq|⟨_,_,m,ea⟩
  · subst a
    exact ⟨_,parallel_join sl sl,_,oe,oe⟩
  exact ⟨_,parallel_join sl (parallel_reverse m.parallel),_,oe,ea⟩

/-- Translate the shared horizontal coordinate to an incidence
    with e. The reverse match in this one neighborhood determines
    the row there. Parallel comparison brings it back, one test at a time. -/
theorem rl_global (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (live : ¬ Origin L e) (ax : AxisOrbit K e o)
    (test : rl_patch L e f) : rl_detect L e f := by
  obtain ⟨_,sl,oe⟩ := (rl_productive g part).slides
  have nf := fun (h : Origin L f) => live (fun t q => ho t
    ((sl.along oe t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  intro x y u v k
  have move (hk : ¬ Origin L k) (hit : ∃ j, L e j) : L x k ↔ L y k := by
    obtain ⟨j,ej⟩ := hit
    obtain ⟨t,pt,et⟩ := rn_raw_probe g part ho ax.1 ej
    obtain ⟨a,p⟩ := rl_address g (part x)
    obtain ⟨U,m,oa⟩ := rl_from_zero ax sl.toParallel oe ⟨_,p.1,fun _ => Iff.rfl⟩
    obtain ⟨V,n,ot⟩ := rl_from_zero ax sl.toParallel oe pt.aligned
    have tr := parallel_join (parallel_reverse m) (parallel_reverse n)
    have at' : (∃ z, U z a ∧ V z t) := ⟨o,oa,ot⟩
    obtain ⟨b,xb⟩ := tr.total x
    obtain ⟨c,yc⟩ := tr.total y
    have tb := (tr.compare live at' xb).mp (axis_unit live ho ax p)
    have eb := links_swap ((tb _ (.inl rfl)).mp (links_swap et))
    have bc := (tr.compare live xb yc).mp u
    have ec := links_swap ((bc _ (.inl rfl)).mp (links_swap eb))
    have row := rl_local_row g part test eb ec bc ((tr.compare nf xb yc).mp v)
    exact ((tr.compare hk xb yc).mpr (fun w _ => row w)) k (.inl rfl)
  exact ⟨fun h => (move (fun z => z x (links_swap h)) (rl_axis_hit g h)).mp h,
    fun h => (move (fun z => z y (links_swap h)) (rl_axis_hit g h)).mpr h⟩

#print axioms rl_move_read
#print axioms rl_local_row
#print axioms rl_from_zero
#print axioms rl_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
