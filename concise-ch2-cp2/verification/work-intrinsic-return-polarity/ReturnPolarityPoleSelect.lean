import ReturnPolarityPoleRecover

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

variable {Y : Type} {R : Y → Y → Prop} {E O : Y} {N' : Y → Y → Prop}
variable {A B : Y → Y → Y → Prop} {G : X → Y → Prop}

/-- A correspondence carrying the reciprocal table carries the original
    incidence, its unit, its origin, and the entire compact table.
    The same correspondence works throughout. -/
theorem po_pole_carry (g : gr_return Q e o M) (r : uf_reply Q e o K L)
    (j : gr_return R E O N') (s : uf_reply R E O A B)
    (m : ∀ x, ∃ u, G x u) (n : ∀ u, ∃ x, G x u) :
    ir_carry G L B ↔ Bridge Q R G ∧ G e E ∧ G o O ∧ ir_carry G K A := by
  have p : DistinctAxis Q e := (ir_iff.mp (ex_reconstruct (gr_exact.mp g))).1
  have q : DistinctAxis R E := (ir_iff.mp (ex_reconstruct (gr_exact.mp j))).1
  obtain ⟨k,l⟩ := (uf_test g).mp r
  obtain ⟨a,b⟩ := (uf_test j).mp s
  constructor
  · intro t
    have d : Bridge (fun _ _ => True) (fun _ _ => True) G := ⟨m,n,fun _ _ => Iff.rfl⟩
    obtain ⟨u,du⟩ := m o
    obtain ⟨v,dv⟩ := m e
    have row := (po_pole_reply g r).2.2.2.1
    have row' := (po_pole_reply j s).2.2.2.1
    have cr : ConstantRow L o e ↔ ConstantRow B u v :=
      ir_carry_all d fun dt => t du dt dv
    obtain ⟨uo,ve⟩ := (row' u v).mp (cr.mp ((row o e).mpr ⟨rfl,rfl⟩))
    subst u v
    have h : Bridge (KernelEdges L) (KernelEdges B) G :=
      ⟨m,n,fun dx dy => ir_edges_map d t dx dy⟩
    have f : Bridge Q R G := by
      refine ⟨m,n,?_⟩
      intro x y i z dx dy
      refine ((po_pole_edges g r).1 x y).trans
        (Iff.trans ?_ ((po_pole_edges j s).1 i z).symm)
      exact ir_carry_exists h fun dw => ir_carry_exists h fun da =>
        and_congr (h.origin dw) (and_congr (ir_carry_sum h dx da dw) (h.edge da dy))
    exact ⟨f,dv,du,fun dx dy dw => (k _ _ _).trans
      ((ir_carry_dual p q f dv true dx dy dw).trans (a _ _ _).symm)⟩
  rintro ⟨f,de,_,_⟩
  exact fun dx dy dw => (l _ _ _).trans
    ((ir_carry_dual p q f de false dx dy dw).trans (b _ _ _).symm)

/-- The outstanding comparison of arbitrary solutions is equivalently
    the comparison of just the reciprocal tables. -/
theorem po_pole_select (g : gr_return Q e o M) (r : uf_reply Q e o K L)
    (j : gr_return R E O N') (s : uf_reply R E O A B) :
    (∃ G, Bridge Q R G) ↔ ∃ G : X → Y → Prop,
      (∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧ ir_carry G L B := by
  constructor
  · intro h
    obtain ⟨G,d,_,_,_,t,_⟩ := (uf_select g r j s).2.mp h
    exact ⟨G,d.left,d.right,t⟩
  rintro ⟨G,m,n,t⟩
  exact ⟨G,((po_pole_carry g r j s m n).mp t).1⟩

#print axioms po_pole_carry
#print axioms po_pole_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
