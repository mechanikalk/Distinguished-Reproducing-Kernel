import ReturnPolaritySelection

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


variable {L : X → X → X → Prop} {R : X → X → Prop}

/-- An equivalence of incident entries preserves the entire
    observation, including the two candidate tables. -/
theorem po_preserve (v : Equivalent Q R) (t : po_observe Q e K L) :
    po_observe R e K L := by
  obtain ⟨s,Y,S,G,E,O,T,d,de,h,k,l⟩ := t
  refine ⟨(po_pin_eq v).mp s,Y,S,G,E,O,T,?_,de,h,k,l⟩
  rcases d with d|d
  · exact .inl ⟨d.left,d.right,fun a b => (v _ _).symm.trans (d.edge a b)⟩
  exact .inr ⟨d.left,d.right,fun a b => (v _ _).symm.trans (d.edge a b)⟩

/-- Changing the incoming side does not change any output. -/
theorem po_exchange (t : po_observe Q e K L) : po_observe (po_other Q) e K L := by
  obtain ⟨q,o,M,h,r⟩ := po_sound t
  have v := (po_unordered q).reverse
  have j := po_move_return h v
  obtain ⟨k,l⟩ := (uf_test h).mp r
  exact po_complete (po_closed q) j ((uf_test j).mpr
    ⟨fun x y z => (k x y z).trans (v.dual e true x y z),
     fun x y z => (l x y z).trans (v.dual e false x y z)⟩)

/-- The two relations read from the two outputs exactly recover
    the input and its opposite, with their order now determined. -/
theorem po_outputs (t : po_observe Q e K L) :
    Equivalent (po_core Q) (Links K) ∧ Equivalent (po_other (po_core Q)) (Links L) ∧
    ((Equivalent Q (Links K) ∧ Equivalent (po_other Q) (Links L)) ∨
     (Equivalent Q (Links L) ∧ Equivalent (po_other Q) (Links K))) := by
  obtain ⟨q,_,_,g,r⟩ := po_sound t
  have k := uf_links g r
  have l : Equivalent (po_other (po_core Q)) (Links L) :=
    fun x y => (po_at g.1 x y).trans ((po_pole_reply g r).2.1 x y)
  refine ⟨k,l,?_⟩
  rcases po_sides q with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨fun x y => (a x y).symm.trans (k x y),
      fun x y => (b x y).symm.trans (l x y)⟩
  exact .inr ⟨fun x y => (b x y).symm.trans (l x y),
    fun x y => (a x y).symm.trans (k x y)⟩

theorem po_repeat (t : po_observe Q e K L) :
    po_observe (Links K) e K L ∧ po_observe (Links L) e K L := by
  rcases (po_outputs t).2.2 with ⟨k,l⟩|⟨l,k⟩
  · exact ⟨po_preserve k t,po_preserve l (po_exchange t)⟩
  exact ⟨po_preserve k (po_exchange t),po_preserve l t⟩

/-- At every finite depth a choice of either output as the new
    geometry keeps all three coordinates of both tables unchanged. -/
theorem po_iterate (t : po_observe Q e K L) (n : Nat)
    (F : Nat → X → X → Prop) (start : Equivalent Q (F 0))
    (step : ∀ j, Equivalent (F (j+1)) (Links K) ∨ Equivalent (F (j+1)) (Links L)) :
    po_observe (F n) e K L := by
  induction n with
  | zero => exact po_preserve start t
  | succ n ih =>
    rcases step n with v|v
    · exact po_preserve v.reverse (po_repeat ih).1
    exact po_preserve v.reverse (po_repeat ih).2

#print axioms po_preserve
#print axioms po_exchange
#print axioms po_outputs
#print axioms po_repeat
#print axioms po_iterate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
