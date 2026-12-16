import RadialGrowthState
import RadialGrowthJoint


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

variable {S : X → Prop}

theorem rg_single (h : ir_table K) (v : K x y a) (w : K x y b) : a=b := by
  obtain ⟨e,o,g,c,eq⟩ := h
  obtain ⟨_,_,_,f⟩ := (ir_read g c).2 x y
  exact (f _ ((eq x y a).mp v)).trans (f _ ((eq x y b).mp w)).symm

/-- A radial image of another solution is automatically closed under
    compact comparisons. Neither injectivity nor reflection is required. -/
theorem rg_exhaust {Y : Type} {L : Y → Y → Y → Prop} (h : ir_table K) (l : ir_table L)
    (i : Y → X) (keep : ∀ u v w, L u v w → K (i u) (i v) (i w))
    (down : ∀ x y, Range.Precedes K x (i y) → ∃ z, i z=x) :
    ∀ x, ∃ z, i z=x := by
  let T := fun x => ∃ z, i z=x
  apply rg_onto h l i keep (S:=T) _ (fun _ => Iff.rfl)
  obtain ⟨u,_⟩ := rg_view l
  apply (rg_fixed h).mpr
  refine ⟨⟨i u,u,rfl⟩,?_,?_⟩
  · rintro x _ ⟨y,rfl⟩ v
    exact down x y v
  rintro _ _ w ⟨a,rfl⟩ ⟨b,rfl⟩ k
  obtain ⟨c,m⟩ := rg_total l a b
  exact ⟨c,rg_single h (keep _ _ _ m) k⟩

/-- One solution on any downward closed subset forces the full set. -/
theorem rg_substate (h : ir_table K) :
    (∀ x y, S y → Range.Precedes K x y → S x) ∧ ir_table (rg_part K S) ↔ ∀ x, S x := by
  refine ⟨?_,fun all => ⟨fun x _ _ _ => all x,rg_whole h all⟩⟩
  rintro ⟨down,l⟩ x
  obtain ⟨u,eq⟩ := rg_exhaust h l Subtype.val (fun _ _ _ k => k)
    (fun y v le => ⟨⟨y,down y _ v.property le⟩,rfl⟩) x
  exact eq ▸ u.property

theorem rg_closed (h : ir_table K) (v : Range.Fixed K S) :
    (∀ y a, S y → rg_other K y a → S a) ↔ ∀ x, S x := by
  refine ⟨?_,fun full _ a _ _ => full a⟩
  intro read x
  have all := (rg_reach h x).mpr v.1
  have down := ((rg_fixed h).mp v).2.1
  obtain ⟨a,w,le⟩ := all
  refine down _ _ ?_ le
  rcases w with s|⟨y,sy,t⟩
  · exact (v.2 _).mpr s
  exact read y a ((v.2 _).mpr sy) t

theorem rg_equiv (h : ir_table K) :
    ((∃ x, S x) ∧ (∀ x, S x ↔ rg_update K S x)) ↔
      Range.Fixed K S ∧ ir_table (rg_part K S) :=
  (rg_populated h).trans (rg_exact h).symm

theorem rg_dual_unique (h : ir_table K) :
    Range.Unique K ↔ ∀ y a, Range.Generated K y → rg_other K y a → Range.Generated K a :=
  (ir_generated h).trans (rg_closed h (rg_generated_fixed h)).symm

#print axioms rg_single
#print axioms rg_exhaust
#print axioms rg_substate
#print axioms rg_closed
#print axioms rg_equiv
#print axioms rg_dual_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
