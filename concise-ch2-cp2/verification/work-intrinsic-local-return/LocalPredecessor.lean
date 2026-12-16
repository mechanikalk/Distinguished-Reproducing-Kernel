import LocalGlue
import LocalReflectionOne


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

/-- All local geometry tests away from the marked neighborhood have
    been removed. No choice of a reflecting map on all points. -/
theorem lg_start (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (loc : lr_first K e f) (nc : Varies K) (ex : Links K e x) :
    ReturnsAt K e f o ∧ script_sign_history K := by
  have cov := lg_cover rep
  obtain ⟨t,pt,et⟩ := lg_probe g cov near nc ex
  have ho := lg_silent g cov et pt nc near
  have axis := lg_axis g rep ho (fun z => z x ex)
  have edges := lr_first_edges ho cov g et pt near loc
  have rot := lr_orient ho cov edges g et pt near
  have r := lg_return g axis ho pt et rot edges
  exact ⟨r,(lg_history r).mp rep⟩

/-- If the first row has no incident point, every point is on its
    pencil. The slide then makes all rows empty. -/
theorem lg_active (s : Productive K e f o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o)
    (many : ∃ a b : X, a≠b) : ¬ Origin (Links K) e := by
  intro he
  have every (x : X) : x=o ∨ Origin (Links K) x := by
    rcases cov x ⟨x,.inr (fun ⟨t,h,_⟩ => he t h),fun _ => Iff.rfl⟩ with eq|⟨_,_,m,ex⟩
    · exact .inl eq
    exact .inr ((m.zero ex).mp he)
  obtain ⟨_,sl,me⟩ := s.slides
  have ho : Origin (Links K) o := by
    intro y oy
    have yo := (every y).resolve_right (fun hy => hy o (links_swap oy))
    have oo : Links K o o := yo ▸ oy
    apply he o
    apply (sl.along me o _).mp oo
    rcases every f with eq|hf
    · exact .inl eq
    exact .inr (fun ⟨t,h,_⟩ => hf t h)
  have all (x : X) : Origin (Links K) x :=
    (every x).elim (fun eq => eq.symm ▸ ho) id
  obtain ⟨a,b,diff⟩ := many
  exact g.thin s (fun y => ⟨fun h => (all a y h).elim,fun h => (all b y h).elim⟩) diff

/-- Excluding the null table and the singleton already suffices
    for the double negation of the entire recovery. -/
theorem lg_weak (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (loc : lr_first K e f)
    (pop : Seed.Populated K) (many : ∃ a b : X, a≠b) :
    ¬¬ (ReturnsAt K e f o ∧ script_sign_history K) := by
  have s := g.productive.mp pop
  have nc := g.varies s many
  intro no
  exact lg_active s (lg_cover rep) g many (fun _ ex => no (lg_start g rep near loc nc ex))

/-- Every occupied label is radial, even before the geometry is known. -/
theorem lg_radial (g : OrbitEquation K e f o) (cell : K x y z) : Radial (Links K) e z := by
  obtain ⟨_,_,_,_,_,_,_,_,track⟩ := (g.read _ _ _).mp cell
  refine track (fun a _ => Radial (Links K) e a) (.inl rfl) ?_
  rintro _ _ _ _ _ ⟨_,_,_,_,_,_,h,_⟩ _
  exact h.1

theorem lg_predecessor (r : ReturnsAt K e f o) (sl : Slide (Links K) f M)
    (me : M o e) (mo : M x o) : K x e o := by
  obtain ⟨p,anc,_⟩ := geometry r
  have rx := (p.predecessor sl me mo).1
  have neg := slide_read p sl me rx mo
  exact (compact_link r).mpr (links_swap ((anchor_edge p.incidence p.moves anc rx).mpr
    ⟨_,p.origin,neg⟩))

#print axioms lg_start
#print axioms lg_active
#print axioms lg_weak
#print axioms lg_radial
#print axioms lg_predecessor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
