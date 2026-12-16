import ReturnEntryDirection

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

/-- The same cell comparison is used for the transverse test and
for the order of the two labels. The diagonal must have a simultaneous
positive probe. Neither a field nor a sign nor a phase is supplied. -/
def ent_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_step Q e o M ∧
  (∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧
    (∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧
      (∃ x y u v, D x u ∧ D y v ∧ Chain H Q x y ∧ ent_same Q x y u v) ∧
      ∀ z, (∀ u v, Chain H Q e u → J u v → Q z v) → z=a) ∧
    ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)) ∧
  (∃ t, ¬ ent_same Q e t t e) ∧ (∃ G, pmv_pair Q G G ∧ Chain G Q e e)

/-- Expose the former pre-cycle conditions at the very same marks. -/
theorem ent_marked :
    ent_frame Q e o M ↔ cpx_base Q e o M ∧ rg_recur Q M := by
  constructor
  · rintro ⟨sym,step,⟨f,D,q,d,r,turn⟩,dir,diag⟩
    have keep : ent_keep Q e o D := by
      intro a ra
      rcases r a ra with eq|⟨H,J,p,⟨x,y,u,v,xu,yv,xy,c⟩,pin⟩
      · exact .inl eq
      exact .inr ⟨H,J,p,⟨x,y,u,v,xu,yv,xy,(c H J p).mp xy⟩,pin⟩
    have old := ent_base_iff.mp ⟨sym,step,f,D,q,d,keep,turn⟩
    have base := (pmr_read old (ent_active old dir)).1
    exact ⟨base,(ent_diagonal base).mpr diag⟩
  rintro ⟨base,r⟩
  obtain ⟨sym,step,f,D,q,d,test,turn⟩ := ent_base_iff.mpr (pmx_restore base)
  refine ⟨sym,step,⟨f,D,q,d,?_,turn⟩,ent_directed base r,(ent_diagonal base).mp r⟩
  intro a ra
  rcases test a ra with eq|⟨H,J,p,⟨x,y,u,v,xu,yv,xy,uv⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨H,J,p,⟨x,y,u,v,xu,yv,xy,(ent_value base p xy).mpr uv⟩,pin⟩

#print axioms ent_frame
#print axioms ent_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
