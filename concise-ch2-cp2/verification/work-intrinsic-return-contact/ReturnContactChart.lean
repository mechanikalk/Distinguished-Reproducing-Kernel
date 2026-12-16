import ReturnContactRead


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

theorem ct_distinct (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (h : sc_read Q e o (fun M => M)) :
    DistinctAxis Q e := by
  have s := sx_graph sym zero ne
  have ax := sc_run_axis sym s zero ne (sc_first Q e) h
  intro x y rx row
  rcases h x rx with eq|⟨M,N,m,frames⟩
  · subst x
    exact ax.pin (fun z => ne ((s.origin _).mpr z))
      ((s.origin _).mp (fun t k => zero _ ((row t).mp k)))
  have atId := frames _ _ (sc_refl Q)
  obtain ⟨v,ev⟩ := m.1.1 e
  have xv : x=v := (atId v).mpr ⟨e,v,rfl,ev,fun _ => Iff.rfl⟩
  subst v
  exact (show x=y from (atId y).mpr ⟨e,x,rfl,ev,fun t => (row t).symm⟩).symm

/-- Build the chart before combining the local returns. In particular,
    the construction does not require a parallel translation at every point. -/
theorem ct_chart (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (ret : sx_return Q e) (read : sc_read Q e o (fun M => M)) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ DistinctAxis Q e ∧
      G e E ∧ G o O ∧ Start R E F O := by
  have s := sx_graph sym zero ne
  have ax := sc_run_axis sym s zero ne (sc_first Q e) read
  have pin : DistinctAxis Q e := ct_distinct sym zero ne read
  obtain ⟨f,nf,ef⟩ := sx_live ne ret
  have reach := sc_reach sym zero ne step ret s ax (sc_orient s (sc_position s turn)) test nf ef
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := step
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨Y,R,G,d,sep⟩ := rb_rows sym zero ne ax turn nf sl ao oe ae reach
  obtain ⟨E,de⟩ := d.left e
  obtain ⟨F,df⟩ := d.left f
  obtain ⟨O,dz⟩ := d.left o
  obtain ⟨A,da⟩ := d.left a
  have sy := ir_push_sym d sym
  have zo := (d.origin dz).mp zero
  have live : ¬ Origin R E := fun silent => ne ((d.origin de).mpr silent)
  have eq := sx_graph sy zo live
  have r := ex_read_map pin (fun _ row => sep _ _ row) d de dz read
  have axis := sc_run_axis sy eq zo live (sc_first R E) r
  have rot := sc_position eq (ir_orientation d sym de turn)
  have thin : Thin R := fun row no => no (sep _ _ row)
  have x0 : ir_push G M A O := ⟨_,_,da,dz,ao⟩
  have x1 : ir_push G M O E := ⟨_,_,dz,de,oe⟩
  obtain ⟨I,p,anc⟩ := sc_spine sy zo thin eq axis rot
    (rb_slide_map d df sl) x1 x0 ((d.edge da de).mp ae) (rb_reach_map d de df reach)
  exact ⟨Y,R,G,E,I,O,d,sep,pin,de,dz,start_iff.mpr ((commute_presents p).mpr
    ⟨anc,(commute_abelian p).mpr (sc_first_abelian p r)⟩)⟩

#print axioms ct_distinct
#print axioms ct_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
