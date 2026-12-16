import ObservedNearSplit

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


theorem on_restrict (c : Coupled K D) (ae : D a e) (bf : D b f) :
    on_patch K e f a b := by
  have read {x u : X} (xu : D x u) : on_match K e f a b x u :=
    ⟨c.2.2 xu ae,c.2.2 xu bf⟩
  intro x _
  obtain ⟨t,tx⟩ := c.2.1 x
  refine ⟨⟨t,read tx⟩,?_⟩
  intro z
  obtain ⟨u,xu⟩ := c.1 x
  obtain ⟨v,zv⟩ := c.1 z
  exact ⟨u,v,read xu,read zv,c.bridge.edge xu zv⟩

theorem on_mixed_of (near : lg_near K e) (f : X) : on_mixed K e f := by
  intro x ex _
  obtain ⟨y,D,c,xy,ay⟩ := near x ex
  obtain ⟨a,ae⟩ := c.2.1 e
  obtain ⟨b,bf⟩ := c.2.1 f
  exact ⟨a,b,four_aligned c.bridge.flip ae xy ay,on_restrict c ae bf⟩

theorem on_sight_change (p : Partner K f i) (h : on_sight K e i) : on_sight K e f := by
  intro x
  rcases h x with z|⟨u,pu,xu⟩
  · exact .inl z
  exact .inr ⟨u,pu.imp id (pair_then p),xu⟩

/-- This equivalence holds with the original, possibly unnormalized,
    transverse mark. It does not require the growth law. -/
theorem on_iff (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (many : ∃ a b : X, a≠b) (ex : Links K e x) :
    lg_near K e ↔ Origin L o ∧ on_sight K e f ∧ on_mixed K e f := by
  constructor
  · intro near
    obtain ⟨_,p,r⟩ := se_return g ax near many ex
    exact ⟨r.spine.origin,on_sight_change p (on_sight_of r),on_mixed_of near f⟩
  rintro ⟨ho,view,test⟩
  exact on_near g ho (pp_cover ax) view test

theorem on_select (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (ho : Origin L o) (ex : Links K e x)
    (view : on_sight K e f) (test : on_mixed K e f) :
    ∃ i, Partner K f i ∧ pp_input K e i o := by
  have many : ∃ a b : X, a≠b := ⟨e,o,fun eq => ho x (eq ▸ ex)⟩
  have near := on_near g ho (lg_cover rep) view test
  obtain ⟨i,p,r⟩ := se_return g (se_axis g rep) near many ex
  exact ⟨i,p,pp_exact.mpr ⟨r,(lg_history r).mp rep⟩⟩

theorem on_exact : cl_datum K ↔
    ∃ e f o x, OrbitEquation K e f o ∧ lg_repeat K e o ∧ Origin L o ∧ Links K e x ∧
      on_sight K e f ∧ on_mixed K e f := by
  constructor
  · intro d
    obtain ⟨e,f,o,h⟩ := cl_unmarked.mp d
    obtain ⟨r,history⟩ := pp_exact.mp h
    obtain ⟨x,ex,_⟩ := px_contact r
    exact ⟨e,f,o,x,r.2,(lg_history r).mpr history,r.spine.origin,ex,on_sight_of r,
      on_mixed_of (fun y _ => r.rawOrient y) f⟩
  rintro ⟨e,f,o,_,g,rep,ho,ex,view,test⟩
  obtain ⟨i,_,input⟩ := on_select g rep ho ex view test
  exact cl_unmarked.mpr ⟨e,i,o,input⟩

#print axioms on_restrict
#print axioms on_mixed_of
#print axioms on_sight_change
#print axioms on_iff
#print axioms on_select
#print axioms on_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
