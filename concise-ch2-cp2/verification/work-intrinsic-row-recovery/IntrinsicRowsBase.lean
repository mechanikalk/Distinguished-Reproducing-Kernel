import SymmetryCoreEntry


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

/-- The same ambient tests, with no hypothesis on duplicate
    names. Equality of names is not equality of physical rows. -/
def ir_base (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ sc_shift Q e o ∧
  (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)

def ir_datum (Q : X → X → Prop) :=
  ∃ e o, ir_base Q e o ∧ sc_cycle Q e o

theorem ir_relax : sc_base Q e o ↔ Thin Q ∧ ir_base Q e o :=
  ⟨fun ⟨s,t,b⟩ => ⟨t,s,b⟩,fun ⟨t,s,b⟩ => ⟨s,t,b⟩⟩

theorem ir_old : sc_datum Q ↔ Thin Q ∧ ir_datum Q := by
  constructor
  · rintro ⟨e,o,g,c⟩
    exact ⟨(ir_relax.mp g).1,e,o,(ir_relax.mp g).2,c⟩
  rintro ⟨t,e,o,g,c⟩
  exact ⟨e,o,ir_relax.mpr ⟨t,g⟩,c⟩

theorem ir_shorten (g : ir_base Q e o) (c : sc_cycle Q e o) :
    sx_return Q e ∧ sc_repeat Q e o := by
  obtain ⟨S,W,run,atE,ret,read⟩ := c
  have r : sx_return Q e := ⟨_,sc_layer run,atE,ret⟩
  obtain ⟨sym,zero,sh,turn,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have ax := sc_run_axis sym s zero ne run read
  have step := sc_step sym zero sh (sc_position s turn) ax
  obtain ⟨f,nf,ef⟩ := sx_live ne r
  obtain ⟨fe,off⟩ := sx_reverse sym zero step ef nf
  refine ⟨r,?_⟩
  intro a ra
  rcases read a ra with eq|⟨M,N,m,h⟩
  · exact .inl eq
  obtain ⟨H,J,j,_,sq⟩ := sc_halve run ne nf ef fe (fun sf => off (ret _ sf)) m
  refine .inr ⟨H,J,j,?_⟩
  intro U V u b
  apply (h _ _ u b).trans
  constructor
  · rintro ⟨t,v,et,tv,row⟩
    obtain ⟨k,tk,kv⟩ := (sq _ _).mp tv
    exact ⟨t,k,v,et,tk,kv,row⟩
  rintro ⟨t,k,v,et,tk,kv,row⟩
  exact ⟨t,v,et,(sq _ _).mpr ⟨k,tk,kv⟩,row⟩

/-- The radial target of a reading has an exact name even
    though other points of the input can have aliases. -/
theorem ir_distinct (g : ir_base Q e o) (p : sc_repeat Q e o) : DistinctAxis Q e := by
  obtain ⟨sym,zero,sh,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have ax := sc_axis sym s zero ne p
  intro x y rx row
  rcases sc_target p rx with eq|⟨_,pin⟩
  · subst x
    exact ax.pin (fun z => ne ((s.origin _).mpr z))
      ((s.origin _).mp (fun t h => zero _ ((row t).mp h)))
  exact pin y fun t => (row t).symm

#print axioms ir_base
#print axioms ir_datum
#print axioms ir_relax
#print axioms ir_old
#print axioms ir_shorten
#print axioms ir_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
