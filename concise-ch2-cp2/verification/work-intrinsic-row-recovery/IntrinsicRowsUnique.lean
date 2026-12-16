import IntrinsicRowsSolve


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}

variable {Z : Type} {S : Z → Z → Prop} {H : X → Z → Prop}

/-- Uniqueness is relative to the given names. No orientation, inverse
    function or choice of representatives is supplied. -/
theorem ir_match (d : Bridge Q R G) (h : Bridge Q S H)
    (sep : ∀ a b, SameRow R a b → a=b) (s : ∀ u v, SameRow S u v → u=v) :
    ∃ T : Y → Z → Prop, Bridge R S T ∧
      (∀ x a u, G x a → H x u → T a u) ∧
      (∀ a u v, T a u → T a v → u=v) ∧
      (∀ u a b, T a u → T b u → a=b) ∧
      ∀ L : Y → Z → Prop, Bridge R S L → (∀ x a u, G x a → H x u → L a u) →
        ∀ a u, L a u ↔ T a u := by
  let T := fun a u => ∃ x, G x a ∧ H x u
  have m : Bridge R S T := by
    constructor
    · intro a
      obtain ⟨x,p⟩ := d.right a
      obtain ⟨u,q⟩ := h.left x
      exact ⟨u,x,p,q⟩
    · intro u
      obtain ⟨x,q⟩ := h.right u
      obtain ⟨a,p⟩ := d.left x
      exact ⟨a,x,p,q⟩
    rintro a b u v ⟨x,p,k⟩ ⟨y,q,l⟩
    exact (d.edge p q).symm.trans (h.edge k l)
  refine ⟨T,m,fun x _ _ p q => ⟨x,p,q⟩,fun _ _ _ k l => s _ _ (m.same_row k l),
    fun _ _ _ k l => sep _ _ (m.flip.same_row k l),?_⟩
  intro L l respects a u
  constructor
  · intro k
    obtain ⟨x,p⟩ := d.right a
    obtain ⟨v,q⟩ := h.left x
    have eq := s _ _ (l.same_row k (respects x a v p q))
    exact ⟨x,p,eq.symm ▸ q⟩
  rintro ⟨x,p,q⟩
  exact respects x a u p q

theorem ir_invariants (d : Bridge Q R G) (h : Bridge Q S H)
    (sep : ∀ a b, SameRow R a b → a=b) (s : ∀ u v, SameRow S u v → u=v)
    {j : Z} (de : G e E) (he : H e j) :
    ∃ T : Y → Z → Prop, Bridge R S T ∧ T E j ∧
      (∀ x a u, G x a → H x u → T a u) ∧ ir_carry_ops T R S E j ∧
      ∀ b, ir_carry T (Dual R E b) (Dual S j b) ∧
        ir_carry T (Projective.quadrance R E b) (Projective.quadrance S j b) ∧
        ir_carry T (Projective.spread R E b) (Projective.spread S j b) := by
  obtain ⟨T,m,key,_⟩ := ir_match d h sep s
  have p : DistinctAxis R E := fun _ k => sep _ _ k
  have q : DistinctAxis S j := fun _ k => s _ _ k
  have dj := key _ _ _ de he
  exact ⟨T,m,dj,key,ir_carry_operations p q m dj,fun b => ⟨ir_carry_dual p q m dj b,
    ir_carry_quadrance p q m dj b,ir_carry_spread p q m dj b⟩⟩

#print axioms ir_match
#print axioms ir_invariants
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
