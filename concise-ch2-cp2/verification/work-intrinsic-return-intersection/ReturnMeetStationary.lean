import ReturnMeetNine
import ReturnMeetStillSupply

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

/-- The final quiet layer and its isolated contact give two readings
which identify e. Their independent cycles would force nine rows. -/
theorem mt_not_still (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (contactO : ∃ t, Q o t) (turns : co_turns Q e o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) : ¬ rb_still Q e := by
  intro fixed
  obtain ⟨de,_,cover,rotate⟩ := mt_st_supply sym step free contactO turns miss fixed
  obtain ⟨_,_,_,_,_,_,_,_,_,f,k,fe,ek,pin⟩ := mt_st_frame sym step free contactO turns miss fixed
  obtain ⟨a,b,ab,p⟩ := cover f
  obtain ⟨c,d,cd,q⟩ := cover k
  have iso (x : X) (u : Same Q a e x) (v : Same Q c e x) : x=e := by
    have fu : Same Q f e x := p.elim (fun h => h.symm ▸ u)
      (fun h => h.symm ▸ mt_mate_same sym rotate ab u)
    have kv : Same Q k e x := q.elim (fun h => h.symm ▸ v)
      (fun h => h.symm ▸ mt_mate_same sym rotate cd v)
    exact pin x (fun t rt xt => fe t rt ((fu t rt).mpr xt)) ((kv k (.inl rfl)).mp ek)
  apply mt_free sym cover rotate de ab cd iso
  intro N s hold swing
  apply mt_free sym cover rotate de cd ab (fun x v u => iso x u v)
  intro T r keep move
  exact mt_nine sym cover rotate ab cd iso r move keep s swing hold

#print axioms mt_not_still
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
