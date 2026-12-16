import ReturnContactLabSplit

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

/-- A displacement requires a single positive alternative at each
edge. Its exceptional source is specified by the same diagonal
motion as in the entry frame. No turn has to serve two contacts. -/
def rcl_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
  (∃ f D G k, sx_quiet Q e f ∧ pmv_turn Q D f e ∧
    (∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧
      (∃ x y u v, D x u ∧ D y v ∧ Chain H Q x y ∧ ent_same Q x y u v) ∧
      ∀ z, (∀ u v, Chain H Q e u → J u v → Q z v) → z=a) ∧
    pmv_pair Q G G ∧ G e k ∧ Q k e ∧
    ∀ x u, M x u → (∃ t, Radial Q e t ∧ Q u t) ∨ x=k ∨
      (Q x e ∧ ∃ t a V, Radial Q f t ∧ Q u t ∧ pmv_turn Q V x a ∧ Radial Q e a)) ∧
  ∃ t, ¬ ent_same Q e t t e

theorem rcl_exact : rcl_frame Q e o M ↔ ent_frame Q e o M := by
  constructor
  · rintro ⟨sym,m,oe,⟨f,D,G,k,q,d,r,g,ek,ke,split⟩,dir⟩
    obtain ⟨step,turn⟩ := rcl_restore sym m oe q g ek ke split
    exact ⟨sym,step,⟨f,D,q,d,r,turn⟩,dir,G,g,k,ek,ke⟩
  intro frame
  have base := (ent_marked.mp frame).1
  obtain ⟨sym,step,⟨f,D,q,d,r,turn⟩,dir,G,g,k,ek,ke⟩ := frame
  have test : ent_keep Q e o D := by
    intro a ra
    rcases r a ra with eq|⟨H,J,p,⟨x,y,u,v,xu,yv,xy,c⟩,pin⟩
    · exact .inl eq
    exact .inr ⟨H,J,p,⟨x,y,u,v,xu,yv,xy,(c H J p).mp xy⟩,pin⟩
  have prior := (ent_local sym step q d).mp test
  exact ⟨sym,step.1,step.2.1,⟨f,D,G,k,q,d,r,g,ek,ke,
    fun _ _ xu => rcl_split base step q d prior turn g ek ke xu⟩,dir⟩

theorem rcl_marked :
    rcl_frame Q e o M ↔ cpx_base Q e o M ∧ rg_recur Q M :=
  rcl_exact.trans ent_marked

theorem rcl_solution :
    ent_datum Q ↔ ∃ e o M, rcl_frame Q e o M ∧
      ∀ D, pmv_pair Q D D → ∀ y u v, D e u → D y v → ent_same Q e y u v := by
  constructor
  · rintro ⟨e,o,M,frame,test⟩
    exact ⟨e,o,M,rcl_exact.mpr frame,test⟩
  rintro ⟨e,o,M,frame,test⟩
  exact ⟨e,o,M,rcl_exact.mp frame,test⟩

#print axioms rcl_exact
#print axioms rcl_marked
#print axioms rcl_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
