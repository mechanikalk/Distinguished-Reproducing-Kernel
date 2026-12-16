import ReturnTransBase
import ReturnTransLayers
import ReturnTransSlide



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


/-- Extend the single contact on the actual binary relation.
    The shift in the conclusion is the shift that was observed. -/
theorem tr_all (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e)
    (nk : ¬ Origin Q k) (ek : sx_quiet Q e k) : Slide Q k M := by
  have ne := tr_live sym zero step
  have s := sx_graph sym zero ne
  have rot := sc_orient s (sc_position s turn)
  have f := tr_move s step
  have sy : ∀ x y, Links (sx_edges Q e o) x y → Links (sx_edges Q e o) y x :=
    fun _ _ => links_swap
  have z := (s.origin o).mp zero
  obtain ⟨u,v,w,q,vw,vu,wu⟩ := f.2.2.1
  have d := tr_every z (tr_live sy z f) ax rot (tr_layers s r)
    (tr_self sy z f) f.1 f.2.1 (tr_resolve sy z f) q vw vu wu
    (fun a => nk ((s.origin _).mpr a)) ((sc_transfer s).mp ek)
  exact bn_move_slide s.reverse d

theorem tr_previous (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e) : sx_step Q e o := by
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  exact ⟨M,a,step.1,ao,step.2.1,ae,fun _ q n _ _ xy =>
    (tr_all sym zero step turn ax r n q).along xy⟩

theorem tr_geometric (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (step : tr_step Q e o M) (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e) : ge_shift Q e o := by
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  refine ⟨M,a,step.1,ao,ae,step.2.1,?_,step.2.2.2⟩
  rintro t q ⟨x,xt⟩
  obtain ⟨y,xy⟩ := step.1.total x
  have sl := tr_all sym zero step turn ax r (fun z => z x (sym _ _ xt)) q
  exact ⟨x,y,xy,xt,(sl.along xy t (.inl rfl)).mp xt⟩

/-- An earlier base already realizes the single-contact test. The
    live direction is obtained from the return of directions. -/
theorem tr_extract (g : ir_base Q e o)
    (ax : AxisOrbit (sx_edges Q e o) e o) (r : sx_return Q e) :
    ∃ M, tr_step Q e o M := by
  obtain ⟨sym,zero,sh,turn,_⟩ := id g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  obtain ⟨f,nf,ef⟩ := sx_live ne r
  have rot := sc_orient s (sc_position s turn)
  have shift := rb_shift_of sym zero sh turn ax
  obtain ⟨M,a,m,_,ae,oe,q,test⟩ := (ge_shift_iff sym).mpr ⟨shift,ge_contact_test g⟩
  obtain ⟨u,uf⟩ := tr_filled ((s.origin o).mp zero) ax rot ((s e a).mp (sym _ _ ae))
    (fun z => nf ((s.origin f).mpr z))
  obtain ⟨x,y,xy,xf,yf⟩ := q f ef ⟨u,(s _ _).mpr uf⟩
  exact ⟨M,m,oe,⟨f,x,y,ef,xy,xf,yf⟩,test⟩

#print axioms tr_all
#print axioms tr_previous
#print axioms tr_geometric
#print axioms tr_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
