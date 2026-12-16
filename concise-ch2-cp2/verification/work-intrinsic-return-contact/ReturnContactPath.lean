import ReturnExtEntry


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

/-- The witnesses, including the run itself, may depend on the
    destination. Only the common leg advances with the quiet layer. -/
def ct_paths (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ U V D S W z b, sc_pair Q U V ∧ sc_pair Q D D ∧ sc_run Q e S W ∧
      U e z ∧ V b z ∧ W D b a ∧ S a ∧ (∀ x, S x → Radial Q a x) ∧
      ge_cross Q e (Chain (Chain U (Reverse V)) (W D)) (Chain (Chain V (Reverse U)) (W D))

/-- The terminal layer itself identifies the endpoint. -/
theorem ct_target (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (h : ct_paths Q e o) (r : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a ∧ ge_cross Q e M N) ∧
      ∀ b, SameRow Q a b → b=a := by
  rcases h a r with eq|⟨U,V,D,S,W,z,b,u,d,run,ez,bz,ba,sa,ret,cross⟩
  · exact .inl eq
  have p := ex_chain sym u (sc_pair_run run d)
  have ea : Chain (Chain U (Reverse V)) (W D) e a := ⟨b,⟨z,ez,bz⟩,ba⟩
  refine .inr ⟨⟨_,_,p,ea,cross⟩,?_⟩
  intro y row
  rcases ret y (rb_layer_row (sc_layer run) row sa) with eq|miss
  · exact eq.symm
  exact (ne ((sc_origin p ea).mpr (fun t h => miss ⟨t,h,(row t).mp h⟩))).elim

/-- Data for the origin argument. Only one return is needed. -/
def ct_axis (Q : X → X → Prop) (e o : X) :=
  sx_return Q e ∧ ∀ a, Radial Q e a → a=o ∨
    (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a

theorem ct_first (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e) (neq : e≠o)
    (h : ct_paths Q e o) : ct_axis Q e o := by
  obtain ⟨_,_,_,S,_,_,_,_,_,run,_,_,_,se,ret,_⟩ := (h e (.inl rfl)).resolve_left neq
  refine ⟨⟨S,sc_layer run,se,fun x hx => ⟨x,ret x hx,fun _ => Iff.rfl⟩⟩,?_⟩
  intro a r
  exact (ct_target sym ne h r).imp id fun ⟨⟨M,N,m,ea,_⟩,pin⟩ => ⟨⟨M,N,m,ea⟩,pin⟩

theorem ct_partner (h : ct_axis Q e o) (r : Radial Q e x) :
    x=o ∨ ∃ M N, sc_pair Q M N ∧ M e x := (h.2 x r).imp id And.left

theorem ct_aligned (neq : e≠o) (h : ct_axis Q e o) (al : Aligned Q e x) :
    Radial Q e x := by
  obtain ⟨z,r,row⟩ := al
  rcases r with rfl|miss
  · exact .inl (((h.2 _ (.inl rfl)).resolve_left neq).2 _ row).symm
  exact .inr fun ⟨w,ew,xw⟩ => miss ⟨w,ew,(row w).mpr xw⟩

#print axioms ct_paths
#print axioms ct_target
#print axioms ct_axis
#print axioms ct_first
#print axioms ct_partner
#print axioms ct_aligned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
