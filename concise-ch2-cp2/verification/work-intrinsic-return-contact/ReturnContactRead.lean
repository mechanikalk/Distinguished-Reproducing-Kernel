import ReturnContactOrigin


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

/-- Recover the full frame rule from one surviving edge per frame.
    The two composite images share a neighbor, hence a row. -/
theorem ct_read (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (zero : Origin Q o) (h : ct_paths Q e o) : sc_read Q e o (fun M => M) := by
  have neq : e≠o := fun eq => ne (eq.symm ▸ zero)
  have loc := ct_first sym ne neq h
  intro a ra
  rcases ct_target sym ne h ra with eq|⟨⟨M,N,m,ea,cross⟩,_⟩
  · exact .inl eq
  refine .inr ⟨M,N,m,?_⟩
  intro U V p b
  obtain ⟨i,j,y,l,k,ei,ej,jy,il,lk,yk⟩ := cross U V p
  have hit : Chain U M e y := ⟨j,ej,jy⟩
  obtain ⟨w,aw⟩ := p.1.1 a
  have move : Chain M U e w := ⟨a,ea,aw⟩
  have wk := (p.2.2 aw lk).mp ((m.2.2 ea il).mp ei)
  have row := ge_touch (ge_same_direction (sc_join p m) (sc_join m p) hit move) yk wk
  constructor
  · intro ab
    have match' := sc_row p aw ab
    exact ⟨j,y,ej,jy,fun t => (row t).trans (match' t)⟩
  rintro ⟨t,v,et,tv,vb⟩
  have yw := sc_row (sc_join p m) hit (show Chain U M e v from ⟨t,et,tv⟩)
  have rw := ct_aligned neq loc ((p.1.2.2 aw e).mp ⟨a,ra,fun _ => Iff.rfl⟩)
  have wo : w≠o := fun eq =>
    ne ((sc_origin m ea).mpr ((sc_origin p aw).mpr (eq.symm ▸ zero)))
  have bw := ((loc.2 w rw).resolve_left wo).2 b
    (fun i => (row i).symm.trans ((yw i).trans (vb i)))
  exact bw.symm ▸ aw

/-- Isolation and turns need only the reference return. -/
theorem ct_start (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ Same Q e x o) :
    Origin Q o ∧ (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  obtain ⟨f,_,q⟩ := sx_live (rb_shift_live sym sh) loc.1
  have same := (test f).resolve_left fun ⟨a,r,hit⟩ => q a r hit
  have off : sx_quiet Q e o := fun a r hit => q a r ((same a r).mpr hit)
  have zero := ct_origin sym neq sh loc turn off
  refine ⟨zero,?_,fun x => (test x).imp id fun row a r hit => zero a ((row a r).mp hit)⟩
  intro x
  obtain ⟨y,D,d,xy,al⟩ := turn x
  exact ⟨y,D,rb_turn_of sym d,xy,al⟩

#print axioms ct_read
#print axioms ct_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
