import BinaryReturnOrigin
import BinaryReturnNearOrient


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

theorem br_pivot (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (ax : AxisOrbit K e o) (test : rl_patch L e f) : rn_pivot K e f := by
  have take {x y u v : X} (h : SameProbes L x y u v) : on_read K x y u v :=
    fun _ _ m => rl_probes h m
  intro x ex
  obtain ⟨a,b,terms⟩ := test x ex
  refine ⟨a,b,?_⟩
  intro y hy
  obtain ⟨⟨p,l,h,back⟩,pairs⟩ := terms y hy
  refine ⟨⟨p,⟨take l,take h⟩,?_⟩,?_⟩
  · intro al w ew read
    have row := back w ew (fun M N m => read.1 M N (br_lift g part m))
      (fun M N m => read.2 M N (br_lift g part m))
    exact ax.regular (fun z => z x ex) ho al (fun t => (row t).symm)
  intro z hz
  obtain ⟨u,v,p1,p2,q1,q2,s,k⟩ := pairs z hz
  exact ⟨u,v,⟨take p1,take p2⟩,⟨take q1,take q2⟩,take s,k⟩

theorem br_local_row (test : rl_patch L e f) (ex : L e x) (ey : L e y)
    (sx : Same L e x y) (sy : Same L f x y) : SameRow L x y := by
  have shift {a j p} (m : SameProbes L p a y j) (s : Same L j x y) : rl_seen L p a x j := by
    intro U V d
    refine (br_seen m U V d).trans ⟨?_,?_⟩
    · rintro ⟨t,jt,h⟩
      exact ⟨t,jt,(total_on_line s (d.1.aligned jt)).mpr h⟩
    rintro ⟨t,jt,h⟩
    exact ⟨t,jt,(total_on_line s (d.1.aligned jt)).mp h⟩
  obtain ⟨a,b,h⟩ := test y ey
  obtain ⟨p,u,v,back⟩ := (h y (.inl ey)).1
  exact back x ex (shift u sx) (shift v sy)

/-- Translate the shared horizontal coordinate to an incidence
    with e. The reverse match in this one neighborhood determines
    the row there. Parallel comparison brings it back, one test at a time. -/
theorem br_global (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (live : ¬ Origin L e) (ax : AxisOrbit K e o)
    (test : rl_patch L e f) : rl_detect L e f := by
  obtain ⟨_,sl,oe⟩ := (br_basis g part).2.2
  have nf := fun (h : Origin L f) => live (fun t q => ho t
    ((sl.along oe t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  intro x y u v k
  have move (hk : ¬ Origin L k) (hit : ∃ j, L e j) : L x k ↔ L y k := by
    obtain ⟨j,ej⟩ := hit
    obtain ⟨t,pt,et⟩ := bn_probe (br_basis g part) ho ax.1 ej
    obtain ⟨a,p⟩ := (br_basis g part).1 x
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
    have row := br_local_row test eb ec bc ((tr.compare nf xb yc).mp v)
    exact ((tr.compare hk xb yc).mpr (fun w _ => row w)) k (.inl rfl)
  exact ⟨fun h => (move (fun z => z x (links_swap h)) (br_axis_hit g h)).mp h,
    fun h => (move (fun z => z y (links_swap h)) (br_axis_hit g h)).mpr h⟩

#print axioms br_pivot
#print axioms br_local_row
#print axioms br_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
