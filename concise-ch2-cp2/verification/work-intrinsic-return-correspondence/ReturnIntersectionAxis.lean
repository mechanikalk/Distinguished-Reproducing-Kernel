import ReturnInducedLeast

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

/-- The generated predicate is stable under the recovered adjoint.  This
    uses the universal closure induction directly, including every root. -/
theorem ix_adjoint (s : Start Q e f o) (u : idc_core Q e f o x) (j : Adjoint Q e f x y) :
    idc_core Q e f o y := by
  intro U v
  have p := s.1.spine
  have l := Seed.moves p.incidence p.moves
  let W := fun a => ∀ b, Adjoint Q e f a b → U b
  suffices w : gp_closed Q e f o W from u W w _ j
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a k
    exact adjoint_unique p (adjoint_unit p) k ▸ v.1
  · intro a b c A B t z k
    have r := (p.incidence.projective_plus p.moves _ _ _).mpr t
    obtain ⟨_,i⟩ := adjoint_exists p r.1
    obtain ⟨_,j'⟩ := adjoint_exists p r.2.1
    obtain ⟨_,q⟩ := l.sum_exists p.origin i.1 j'.1
    exact adjoint_unique p (i.add p j' t q) k ▸ v.2.1 (A _ i) (B _ j') q
  · intro a b A t z k
    obtain ⟨_,i⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr t).1
    obtain ⟨_,z',q⟩ := i.negative p k ⟨o,p.origin,t⟩
    exact v.2.2.1 (A _ i) (p.pin z' ▸ q)
  · intro a b c A B t z k
    obtain ⟨_,i⟩ := adjoint_exists p (product_axes t).1
    obtain ⟨_,j'⟩ := adjoint_exists p (product_axes t).2
    obtain ⟨_,q⟩ := p.product j'.1 i.1
    exact adjoint_unique p (i.product p j' t q) k ▸ v.2.2.2.1 (B _ j') (A _ i) q
  · intro a b A t z k
    obtain ⟨_,i⟩ := adjoint_exists p (product_axes t).1
    exact v.2.2.2.2.1 (A _ i) (cx_ab s (i.inverse p k t))
  · intro a b A t z k
    obtain ⟨_,q⟩ := p.product k.1 k.1
    exact v.2.2.2.2.2.1 (A _ (k.product p k t q)) q
  intro a b c A _ g z k
  obtain ⟨eq,_⟩ := p.incidence.coords p.moves g (p.incidence.axis p.origin k.radial) (fun _ => Iff.rfl)
  exact A _ (eq.symm ▸ k)

/-- Every grid description of a generated point has generated coordinates. -/
theorem ix_coords (s : Start Q e f o) (u : idc_core Q e f o x) (g : Grid Q e f a b x) :
    idc_core Q e f o a ∧ idc_core Q e f o b := by
  have p := s.1.spine
  have l := Seed.moves p.incidence p.moves
  have v := idc_closed Q e f o
  obtain ⟨_,neg⟩ := l.solve p.origin (.inl rfl) (zero_axis p.origin)
  have zero := v.2.1 v.1 (v.2.2.1 v.1 neg) neg
  let W := fun z => idc_core Q e f o z ∧ ∀ i j, Grid Q e f i j z →
    idc_core Q e f o i ∧ idc_core Q e f o j
  have scalar {z} (r : Radial Q e z) (c : idc_core Q e f o z) : W z := by
    refine ⟨c,?_⟩
    intro i j k
    obtain ⟨a',b'⟩ := p.incidence.coords p.moves k (p.incidence.axis p.origin r) (fun _ => Iff.rfl)
    exact ⟨a'.symm ▸ c,b'.symm ▸ zero⟩
  suffices w : gp_closed Q e f o W from (u W w).2 _ _ g
  refine ⟨scalar (.inl rfl) v.1,fun A B t => scalar t.1 (v.2.1 A.1 B.1 t),?_,
    fun A B t => scalar (product_axis t) (v.2.2.2.1 A.1 B.1 t),
    fun A t => scalar (product_axes t).2 (v.2.2.2.2.1 A.1 t),
    fun A t => scalar (product_axes t).1 (v.2.2.2.2.2.1 A.1 t),?_⟩
  · intro i j A t
    exact scalar ((p.incidence.projective_plus p.moves _ _ _).mpr t).2.1 (v.2.2.1 A.1 t)
  intro i j z A B t
  refine ⟨v.2.2.2.2.2.2 A.1 B.1 t,?_⟩
  intro k l w
  obtain ⟨a',b'⟩ := p.incidence.coords p.moves t w (fun _ => Iff.rfl)
  exact ⟨a' ▸ A.1,b' ▸ B.1⟩

#print axioms ix_adjoint
#print axioms ix_coords
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
