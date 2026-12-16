import ReturnEntryValue

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Sharing just one positive probe forces agreement for every
probe, before the recurrence and product tests. -/
theorem ent_positive (base : cpx_base Q e o M) (p : pmv_pair Q P T)
    (xy : Chain P Q x y) (uv : Chain P Q u v) :
    ∀ H J, pmv_pair Q H J → Chain H Q x y → Chain H Q u v := by
  obtain ⟨a,xa,ay⟩ := xy
  obtain ⟨b,ub,bv⟩ := uv
  rintro H J test ⟨i,xi,iy⟩
  have m := (cpx_pairs base).1 _ _ p
  have n := (cpx_pairs base).1 _ _ test
  have row := ge_touch (ge_same_direction m n xa xi) ay iy
  obtain ⟨j,uj⟩ := test.1.1 u
  have old := cpx_read base
  obtain ⟨zero,turns,_⟩ := rdr_geometry old
  obtain ⟨sym,step,_,f,D,q,d,fe,_,r⟩ := old
  have ne := ex_live_e sym step
  have nf : ¬ Origin Q f := fun z => ne ((d.origin fe).mp z)
  have live : ¬ Origin Q x := fun h => (sc_origin m xa).mp h y ay
  have same := co_faithful sym zero ne (rg_keep_axis r).1 (ge_off sym nf q) turns.1
    m n live xa xi row ub uj
  exact ⟨j,uj,(same v).mp bv⟩

theorem ent_value (base : cpx_base Q e o M) (p : pmv_pair Q P T)
    (xy : Chain P Q x y) : ent_same Q x y u v ↔ Chain P Q u v :=
  ⟨fun a => (a _ _ p).mp xy,fun uv H J m =>
    ⟨ent_positive base p xy uv H J m,ent_positive base p uv xy H J m⟩⟩

/-- All the original positive cells represent just one value. -/
theorem ent_cell (base : cpx_base Q e o M) (xy : Q x y) :
    ent_same Q x y u v ↔ Q u v :=
  (ent_value base (pmv_of (sc_refl Q)) (ent_identity.mpr xy)).trans ent_identity

/-- There is no preferred external codomain of values. Every
positive probe has a representative on the chosen reference row. -/
theorem ent_reference (base : cpx_base Q e o M) (p : pmv_pair Q H J)
    (h : Chain H Q x y) : ∃ t, ent_same Q x y e t := by
  obtain ⟨_,k,ek⟩ := cpx_pairs base
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨t,kt⟩ := p.2.1.1 k
  exact ⟨t,(ent_value base p h).mpr ⟨a,ea,p.2.2 ea kt ek⟩⟩

#print axioms ent_positive
#print axioms ent_value
#print axioms ent_cell
#print axioms ent_reference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
