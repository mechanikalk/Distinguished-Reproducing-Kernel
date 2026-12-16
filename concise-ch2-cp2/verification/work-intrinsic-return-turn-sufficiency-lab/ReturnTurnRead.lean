import ReturnTurnColumns

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1400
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

variable {A B C G H J P T U V : X → X → Prop} {r q : X}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Two joint positive tests and their simultaneous zero alternatives.
  Both columns use only the given contact relation. -/
def ts_columns (Q : X → X → Prop) (e f u v x y : X) :=
  ts_cell Q u x e y ∧ ts_cell Q v x f y

theorem ts_read (base : cpx_base Q e o M) (q : sx_quiet Q e f)
    (d : Bridge Q Q V) (ret : ∀ a b i j, V a i → V b j → ent_same Q a b i j)
    (nf : ¬ Origin Q f) (ue : V u e) (vf : V v f) :
    (∀ x y, V x y → ts_columns Q e f u v x y) ∧
    Bridge Q Q (ts_columns Q e f u v) := by
  have ne := ex_live_e base.1 base.2.1
  have nu : ¬ Origin Q u := fun z => ne ((d.origin ue).mp z)
  have nv : ¬ Origin Q v := fun z => nf ((d.origin vf).mp z)
  have contains : ∀ x y, V x y → ts_columns Q e f u v x y :=
    fun x y h => ⟨(ts_cell_iff base nu ne).mpr (ret _ _ _ _ ue h),
      (ts_cell_iff base nv nf).mpr (ret _ _ _ _ vf h)⟩
  have unique {x y z} (xy : ts_columns Q e f u v x y) (xz : V x z) : SameRow Q z y := by
    apply ts_axes base nf q
    · apply ts_direction base ne
      exact ent_equiv.2.2 _ _ _ _ _ _ (ent_equiv.2.1 _ _ _ _ (ret _ _ _ _ ue xz))
        ((ts_cell_iff base nu ne).mp xy.1)
    apply ts_direction base nf
    exact ent_equiv.2.2 _ _ _ _ _ _ (ent_equiv.2.1 _ _ _ _ (ret _ _ _ _ vf xz))
      ((ts_cell_iff base nv nf).mp xy.2)
  refine ⟨contains,⟨?_,?_,?_⟩⟩
  · intro x
    obtain ⟨y,h⟩ := d.left x
    exact ⟨y,contains _ _ h⟩
  · intro y
    obtain ⟨x,h⟩ := d.right y
    exact ⟨x,contains _ _ h⟩
  intro x y i j xi yj
  obtain ⟨a,xa⟩ := d.left x
  obtain ⟨b,yb⟩ := d.left y
  exact (d.edge xa yb).trans (((unique xi xa) b).trans
    ((Iff.intro (base.1 i b) (base.1 b i)).trans (((unique yj yb) i).trans
      (Iff.intro (base.1 j i) (base.1 i j)))))

/-- The simultaneous test propagates through a paired change.
    It need never be tested again at the output. -/
theorem ts_stable (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (xa : H x a) (yb : H y b) (h : ts_cell Q u x e y) : ts_cell Q u a e b := by
  rcases h with ⟨s,t⟩|⟨A,B,m,⟨i,ui,ix⟩,⟨j,ej,jy⟩⟩
  · exact .inl ⟨oc_quiet sym p xa s,oc_quiet sym p yb t⟩
  obtain ⟨k,ik⟩ := p.2.1.1 i
  obtain ⟨l,jl⟩ := p.2.1.1 j
  exact .inr ⟨_,_,pmv_join m (pmv_of (sc_swap sym p)),
    ⟨k,⟨i,ui,ik⟩,sym _ _ ((p.2.2 xa ik).mp (sym _ _ ix))⟩,
    ⟨l,⟨j,ej,jl⟩,sym _ _ ((p.2.2 yb jl).mp (sym _ _ jy))⟩⟩

#print axioms ts_columns
#print axioms ts_read
#print axioms ts_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
