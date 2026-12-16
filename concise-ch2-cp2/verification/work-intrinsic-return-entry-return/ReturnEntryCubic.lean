import ReturnEntryPairing
import ReturnEntryLevels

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
variable {L : X → X → X → Prop}

/-- The negative unit level alone supplies the projective arithmetic.
Recover both full faces from the one comparison, including the inverse
and zero branches, on the original labels. -/
theorem ent_cubic (s : rf_solution Q e K L) (zero : Origin Q o) :
    ∃ a, po_neg Q o e a ∧ a ≠ e ∧
      let B := ent_kernel Q e
      let P := fun x y => B x y a
      Equivalent (Links K) P ∧ Equivalent (Links L) (fun x y => B x y e) ∧
      (∀ x y t, B y x t ↔ Projective.pairing P e x y t) ∧
      (∀ x y z, K x y z ↔ ∃ t u, B y x t ∧ Projective.plus P e e t u ∧ Cube P e u z) ∧
      (∀ x y z, L x y z ↔ ∃ t u, B y x t ∧ Projective.minus P e e t u ∧
        ∃ d, Cube P e u d ∧ ((Origin P d ∧ Origin P z) ∨ Projective.inverse P e d z)) := by
  obtain ⟨a,_,_,ne,neg,_,k,l,_⟩ := ent_levels s zero
  let P := fun x y => ent_kernel Q e x y a
  have eq : Equivalent (Links K) P := k
  obtain ⟨_,_,_,w,M,D,N,_,_,g,first,_⟩ := oc_again s
  have base := cf_move_base first g.1
  have pair (x y t : X) : ent_kernel Q e y x t ↔ Projective.pairing P e x y t :=
    ((ent_both s).1 y x t).symm.trans ((ent_pairing base).trans (eq.pairing e x y t))
  obtain ⟨_,pos,other⟩ := ent_equation.mp (rf_again s).1
  refine ⟨a,neg,ne,k,l,pair,?_,?_⟩
  · intro x y z
    apply ((pos x y z).trans (eq.dual e true x y z)).trans
    constructor
    · rintro ⟨u,⟨t,read,step⟩,out⟩
      exact ⟨t,u,(pair x y t).mpr read,step,out⟩
    rintro ⟨t,u,read,step,out⟩
    exact ⟨u,⟨t,(pair x y t).mp read,step⟩,out⟩
  intro x y z
  apply ((other x y z).trans (eq.dual e false x y z)).trans
  constructor
  · rintro ⟨u,⟨t,read,step⟩,out⟩
    exact ⟨t,u,(pair x y t).mpr read,step,out⟩
  rintro ⟨t,u,read,step,out⟩
  exact ⟨u,⟨t,(pair x y t).mp read,step⟩,out⟩

#print axioms ent_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
