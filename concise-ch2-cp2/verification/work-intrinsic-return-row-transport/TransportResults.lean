import TransportFaces
import TransportRepeat
import TransportCompose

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

/-- Agreement with the earlier observation is now a theorem. -/
theorem tl_previous (w : rw_marked Q e o f M D P) :
    Concise.ContactInput.readings Q e K L ↔ observe Q e K L :=
  (tl_formula w).trans ((rax_formula w).symm.trans (rax_literal w).symm)

theorem tl_degrees (w : rw_marked Q e o f M D P) :
    Concise.ContactInput.readings Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
      rd_height Q e o i ∧ rd_height Q e o j :=
  (tl_previous w).trans ((rax_literal w).trans ((rax_degree w).trans
    (and_congr (rd_equiv w) (rd_equiv w))))

theorem tl_again (w : rw_marked Q e o f M D P) (d : Equivalent Q N)
    (r : Concise.ContactInput.readings Q e K L) : Concise.ContactInput.readings N e K L := by
  obtain ⟨k,l⟩ := (tl_formula w).mp r
  exact (tl_formula (au_marked d w)).mpr
    ⟨fun x y z => (k x y z).trans ⟨au_compact d,au_compact d.reverse⟩,
     fun x y z => (l x y z).trans ⟨au_partner d,au_partner d.reverse⟩⟩

theorem tl_pair (w : rw_marked Q e o f M D P) :
    Concise.ContactInput.readings Q e (ac_compact Q e o) (ac_partner Q e o) :=
  (tl_formula w).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

/-- The input can be recovered from the translated rows before either
    table is evaluated. Both stationary readings then reproduce exactly. -/
theorem tl_return (h : rows Q) :
    let N := tl_missing (translateAll Q)
    ∃ e o f M D P K L, rw_marked Q e o f M D P ∧ Equivalent Q N ∧
      Concise.ContactInput.readings Q e K L ∧ Concise.ContactInput.readings N e K L ∧
      (∀ U V, Concise.ContactInput.readings N e U V →
        (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z)) ∧
      (∀ i j, Concise.ContactInput.readings Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        rd_height Q e o i ∧ rd_height Q e o j) ∧
      rax_solution Q e K L ∧
      ∀ T, pure_chain K L
        (rows Q ∧ rows N ∧ Equivalent Q N ∧ Concise.ContactInput.readings N e K L ∧
          (∀ b x u, translateAll N b x u ↔ translateAll Q b x u) ∧
          (∀ b x v z, variation N b x v z ↔ variation Q b x v z) ∧
          ∀ Z W, pure_chain K L Z W → (W ↔ Z)) T → T := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨d,n,_,t,_,s⟩ := tl_repeat h
  have r := tl_pair w
  have u := tl_again w d r
  have g := au_build w
  refine ⟨e,o,f,M,D,P,_,_,w,d,r,u,?_,fun _ _ => tl_degrees w,
    rax_solution_iff.mpr g,au_register _ ⟨h,n,d,u,t,s,fun _ _ => au_chain_iff g⟩ X Q e _ _ g⟩
  intro U V p
  obtain ⟨k,l⟩ := (tl_formula w).mp (tl_again (au_marked d w) d.reverse p)
  exact ⟨fun x y z => (k x y z).symm,fun x y z => (l x y z).symm⟩

#print axioms tl_previous
#print axioms tl_degrees
#print axioms tl_again
#print axioms tl_pair
#print axioms tl_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
