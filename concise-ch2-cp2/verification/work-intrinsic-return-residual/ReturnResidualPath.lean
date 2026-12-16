import ReturnContactMeasure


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
def rs_paths (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ U V D S W z b, sc_pair Q U V ∧ sc_pair Q D D ∧ sc_run Q e S W ∧
      U e z ∧ V b z ∧ W D b a ∧ S a ∧ (∀ x, S x → Radial Q a x)

/-- The terminal layer itself identifies the endpoint. -/
theorem rs_target (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (h : rs_paths Q e o) (r : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧
      ∀ b, SameRow Q a b → b=a := by
  rcases h a r with eq|⟨U,V,D,S,W,z,b,u,d,run,ez,bz,ba,sa,ret⟩
  · exact .inl eq
  have p := ex_chain sym u (sc_pair_run run d)
  have ea : Chain (Chain U (Reverse V)) (W D) e a := ⟨b,⟨z,ez,bz⟩,ba⟩
  refine .inr ⟨⟨_,_,p,ea⟩,?_⟩
  intro y row
  rcases ret y (rb_layer_row (sc_layer run) row sa) with eq|miss
  · exact eq.symm
  exact (ne ((sc_origin p ea).mpr (fun t h => miss ⟨t,h,(row t).mp h⟩))).elim


theorem rs_first (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e) (neq : e≠o)
    (h : rs_paths Q e o) : ct_axis Q e o := by
  obtain ⟨_,_,_,S,_,_,_,_,_,run,_,_,_,se,ret⟩ := (h e (.inl rfl)).resolve_left neq
  exact ⟨⟨S,sc_layer run,se,fun x hx => ⟨x,ret x hx,fun _ => Iff.rfl⟩⟩,
    fun _ => rs_target sym ne h⟩

theorem rs_forget (h : ct_paths Q e o) : rs_paths Q e o := by
  intro a ra
  rcases h a ra with eq|⟨U,V,D,S,W,z,b,u,d,run,ez,bz,ba,sa,ret,_⟩
  · exact .inl eq
  exact .inr ⟨U,V,D,S,W,z,b,u,d,run,ez,bz,ba,sa,ret⟩

/-- The run can be shortened without testing the order of any
    two motions. -/
theorem rs_halves (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (zero : Origin Q o) (step : sx_step Q e o) (h : rs_paths Q e o)
    (ra : Radial Q e a) : a=o ∨
      ∃ U V D z b t, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ D b t ∧ D t a := by
  have neq : e≠o := fun eq => ne (eq.symm ▸ zero)
  have loc := rs_first sym ne neq h
  obtain ⟨f,nf,ef⟩ := sx_live ne loc.1
  rcases h a ra with eq|⟨U,V,D,S,W,z,b,u,d,run,ez,bz,ba,_,ret⟩
  · exact .inl eq
  have p := ex_chain sym u (sc_pair_run run d)
  have ea : Chain (Chain U (Reverse V)) (W D) e a := ⟨b,⟨z,ez,bz⟩,ba⟩
  obtain ⟨T,t,_,sq⟩ := ct_even sym ne zero step p ea nf ef run ret d
  obtain ⟨v,bv,va⟩ := (sq _ _).mp ba
  exact .inr ⟨U,V,T,z,b,v,u,t,ez,bz,bv,va⟩

#print axioms rs_paths
#print axioms rs_target
#print axioms rs_first
#print axioms rs_forget
#print axioms rs_halves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
