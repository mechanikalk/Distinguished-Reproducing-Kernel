import ReturnBasisConditions
import ReturnBasisShiftOrigin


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

/-- Stationarity of the reference propagates first to every radial row,
    including the exceptional row, and then to the entire graph. -/
theorem rb_axis_still (ne : ¬ Origin Q e) (loc : rb_local Q e o) (fixed : rb_still Q e)
    (al : Aligned Q e x) : rb_still Q x := by
  have atAxis {y} (ey : Aligned Q e y) : SameRow Q o y ∨ SameRow Q e y := by
    obtain ⟨a,ra,row⟩ := ey
    rcases rb_shift_partner ne loc ra with eq|⟨_,_,p,ea⟩
    · exact .inl (eq ▸ row)
    exact .inr (fun t => (fixed _ _ p _ ea t).trans (row t))
  intro M N m z xz
  have either := atAxis al
  have other := atAxis ((m.1.2.2 xz e).mp al)
  obtain ⟨v,ev⟩ := m.1.1 e
  have eq := fixed _ _ m _ ev
  intro t
  rcases either with ox|ex
  · rcases other with oz|ez
    · exact (ox t).symm.trans (oz t)
    obtain ⟨u,tu⟩ := m.2.1.1 t
    have xt := (m.2.2 xz tu).trans ((ez u).symm.trans ((eq u).trans (m.2.2 ev tu).symm))
    exact xt.trans (ez t)
  obtain ⟨u,ut⟩ := m.2.1.2.1 t
  exact (ex t).symm.trans ((eq t).trans ((m.2.2 ev ut).symm.trans
    ((ex u).trans (m.2.2 xz ut))))

theorem rb_uniform (h : rb_constraints Q e o) (fixed : rb_still Q e) :
    ∀ x, rb_still Q x := by
  intro x M N m z xz
  obtain ⟨y,D,d,xy,al,_⟩ := h.2.2.2 x
  obtain ⟨w,t,xw,yt,wt⟩ := d.2.2.2 M N m _ _ xy
  have row := rb_axis_still (rb_shift_live h.1 h.2.1) h.2.2.1 fixed al _ _ m _ yt
  intro u
  obtain ⟨v,uv⟩ := d.1 u
  exact (d.2.2.1 xy uv).trans ((row v).trans
    ((d.2.2.1 wt uv).symm.trans (sc_row m xw xz u)))

/-- If there is no transverse point, every radial point must take the
    exception in its diagonal test. Even the reference is stationary. -/
theorem rb_transverse (h : rb_constraints Q e o)
    (none : ∀ f, sx_quiet Q e f → False) : ∀ x, rb_still Q x := by
  have ne := rb_shift_live h.1 h.2.1
  have only (x : X) (r : Radial Q e x) : x=o := by
    rcases h.2.2.1 x x r r with eq|eq|⟨_,_,_,_,_,_,m,_,_,_,w,sx,_⟩
    · exact eq
    · exact eq
    obtain ⟨_,run,ex,_⟩ := rb_trace w
    have nx : ¬ Origin Q x := fun z => ne ((sc_origin (sc_pair_run run m) ex).mpr z)
    have live := sc_layer run (fun A => ∀ t, ¬ Origin Q t → A t → False)
      (fun t _ q => none t q) (by
        rintro _ prev _ _ ⟨_,ny,hy,_⟩
        exact prev _ ny hy)
    exact (live x nx sx).elim
  apply rb_uniform h
  intro M N m t et
  obtain ⟨a,ra,row⟩ := m.1.aligned et
  have eq := (only a ra).trans (only e (.inl rfl)).symm
  exact eq ▸ row

#print axioms rb_axis_still
#print axioms rb_uniform
#print axioms rb_transverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
