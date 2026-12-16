import RadialGrowthView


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

theorem rg_fixed (h : ir_table K) :
    Range.Fixed K S ↔ (∃ x, S x) ∧ (∀ x y, S y → Range.Precedes K x y → S x) ∧
      ∀ x y z, S x → S y → K x y z → S z := by
  have le := (rg_radial h).1
  constructor
  · rintro ⟨inh,ret⟩
    exact ⟨inh,fun x y sy xy => (ret x).mpr ⟨y,.inl sy,xy⟩,
      fun x y z sx sy k => (ret z).mpr ⟨z,.inr ⟨x,y,sx,sy,k⟩,le z⟩⟩
  rintro ⟨inh,down,out⟩
  refine ⟨inh,fun x => ⟨fun sx => ⟨x,.inl sx,le x⟩,?_⟩⟩
  rintro ⟨y,sy,xy⟩
  exact down x y (sy.elim id (fun ⟨_,_,sa,sb,k⟩ => out _ _ _ sa sb k)) xy

theorem rg_generated_fixed (h : ir_table K) : Range.Fixed K (Range.Generated K) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d,_,_,k,_,_,r,_⟩ := rg_view h
  exact (ir_fixed_map d k (fun dx => ir_generated_map d k dx)).mpr (Range.generated_fixed r)

/-- No old point with a neighbour loses all its neighbours when the
    state is restricted. On a fixed state this exactly detects fullness. -/
theorem rg_contact (h : ir_table K) (v : Range.Fixed K S) :
    (∀ x, S x → (∃ y, Links K x y) → ∃ y, S y ∧ Links K x y) ↔ ∀ x, S x := by
  refine ⟨?_,fun all _ _ h => h.imp (fun y k => ⟨all y,k⟩)⟩
  intro see
  obtain ⟨_,_,_,L,G,_,_,_,_,_,_,d,_,_,k,_,_,r,hist⟩ := rg_view h
  obtain ⟨T,fix,p⟩ := ir_push_fixed d k v
  have all : ∀ u, T u := by
    apply (joint_hull_fixed r ((script_sign_basis r).mp hist).2 fix).mp
    intro u small nu
    obtain ⟨x,dx⟩ := d.right u
    obtain ⟨w,m,c⟩ := joint_hull_polar r nu
    have sx := (p dx).mpr (Range.contains r fix 1 u small)
    have nx := fun z => nu ((d.origin dx).mp z)
    obtain ⟨y,sy,xy⟩ := see x sx ((rg_radial h).2.2.2.2 x nx)
    obtain ⟨z,dy⟩ := d.left y
    exact ⟨w,(rg_detect r m c fix).mp ⟨z,(p dy).mp sy,(d.edge dx dy).mp xy⟩,m,c⟩
  intro x
  obtain ⟨u,dx⟩ := d.left x
  exact (p dx).mpr (all u)

theorem rg_contact_unique (h : ir_table K) :
    Range.Unique K ↔
      ∀ x, Range.Generated K x → (∃ y, Links K x y) → ∃ y, Range.Generated K y ∧ Links K x y :=
  (ir_generated h).trans (rg_contact h (rg_generated_fixed h)).symm

#print axioms rg_fixed
#print axioms rg_generated_fixed
#print axioms rg_contact
#print axioms rg_contact_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
