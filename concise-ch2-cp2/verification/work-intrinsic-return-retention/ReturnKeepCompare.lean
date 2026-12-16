import ReturnKeepLoop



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


variable {L A B : X → X → X → Prop}

variable {U V : X → X → X → Prop}

/-- Two independent routes with the same incidence give identical
    pairs exactly when one diagonal measurement agrees. The comparison
    points may even be different. Neither route supplies a marked unit. -/
theorem kp_compare (h : kp_loop K L A) (g : kp_loop U V B)
    (v : Equivalent (Links K) (Links U)) (x y : X) :
    (∃ a, ReadS A x x a ∧ ReadS B y y a) ↔
      Agree A B ∧ Agree (sh_table A) (sh_table B) := by
  obtain ⟨e,f,o,_,_,_,_,left⟩ := kp_select h
  obtain ⟨i,j,k,_,_,_,_,right⟩ := kp_select g
  obtain ⟨_,r,_,p,_⟩ := left _ h.2.1
  obtain ⟨_,s,_,q,_⟩ := right _ g.2.1
  constructor
  · rintro ⟨a,l,t⟩
    have eq := (((dg_read r).1 x a).mp l).symm.trans (((dg_read s).1 y a).mp t)
    subst i
    have same : Agree A B := fun b c d =>
      (p b c d).trans ((v.dual e true b c d).trans (q b c d).symm)
    exact ⟨same,sh_congr same⟩
  rintro ⟨same,_⟩
  have row : ConstantRow B o e := fun b => (same o b e).mp (r.1.1 b)
  exact ⟨e,((dg_read r).1 x e).mpr rfl,
    ((dg_read s).1 y e).mpr ((datum_sound s.datum).constant e row).2⟩

/-- A partial function as input already fixes the pair across
    independent choices of both replies. No measurements are supplied. -/
theorem kp_independent (h : kp_loop K L A) (g : kp_loop K V B)
    (single : ∀ x y z t, K x y z → K x y t → z=t) :
    Agree A B ∧ Agree (sh_table A) (sh_table B) := by
  obtain ⟨e,f,o,st,row,_,_,left⟩ := kp_select h
  obtain ⟨i,j,k,base,col,_,_,right⟩ := kp_select g
  have ko := (sx_table st).spine.pin (sx_table base).spine.origin
  subst k
  have ei := single o o e i (row o) (col o)
  have r := (left _ h.2.1).2.1
  have s := (right _ g.2.1).2.1
  exact (kp_compare h g (fun _ _ => Iff.rfl) o o).mp
    ⟨e,((dg_read r).1 o e).mpr rfl,((dg_read s).1 o e).mpr ei⟩

#print axioms kp_compare
#print axioms kp_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
