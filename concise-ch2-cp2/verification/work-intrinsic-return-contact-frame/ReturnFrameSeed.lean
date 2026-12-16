import ReturnFrameAlign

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

/-- The weak stage before choosing a sign. This intermediate has no
product constraint, growing displacement or specified polarity. -/
def cf_seed (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ ct_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f

theorem cf_seed_of (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (zero : Origin Q o) (turns : co_turns Q e o) : cf_seed Q e o M := by
  obtain ⟨turn,f,D,q,d,fe,t⟩ := turns
  have live := ex_live_e sym step
  have nf : ¬ Origin Q f := fun z => live ((d.origin fe).mp z)
  have axis := co_axis t
  have st : co_stage Q e o := ⟨sym,zero,⟨M,step⟩,turn,axis⟩
  obtain ⟨_,_,r,se,ek,pin⟩ := co_ref t (fun eq => live (eq.symm ▸ zero))
  exact ⟨sym,step,⟨⟨_,sc_layer (sc_twice Q e),⟨f,nf,q,co_reverse st nf q⟩,
    co_one_time st r se ek pin⟩,axis⟩,turn,f,nf,q⟩

theorem cf_classify (g : cf_seed Q e o M) (x : X) :
    (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t) :=
  ex_classify g.1 g.2.1 g.2.2.1.1 (fun _ r => ct_partner g.2.2.1 r) g.2.2.2.1 x

theorem cf_empty (g : cf_seed Q e o M) :
    Origin Q o ∧ (∀ x, Origin Q x ↔ x=o) :=
  ⟨(cf_classify g o).1.mpr rfl,fun x => (cf_classify g x).1⟩

#print axioms cf_seed
#print axioms cf_seed_of
#print axioms cf_classify
#print axioms cf_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
