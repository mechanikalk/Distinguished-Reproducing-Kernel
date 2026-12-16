import SymFix

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- The three slots of the graph move together. This recovers the unit
   from the graph even though no mark is fixed in the definition. -/
theorem graph_iff (r : ReturnsAt K e f o) :
    Corresponds D K K ↔ Bridge (Links K) (Links K) D ∧ D e e := by
  have h : RealizesTable (Links K) e f o K := ⟨r.datum,datum_links r.datum⟩
  exact state_iff h h

theorem mirror_graph (r : ReturnsAt K e f o) :
    Corresponds (Twin (Links K) e f) K K ∧ Crosses K (Twin (Links K) e f) := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have m : Abelian (Links K) e f :=
    fun {_ _ _} h => dilation_order p d.1.geometry.anchor d.2 h
  have t := twin_bridge p ((commute_abelian p).mpr m)
  have tab := exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl)
  exact ⟨(graph_iff r).mpr ⟨t,twin_pivot p⟩,(crosses_agree tab).mpr (crosses_twin p m true)⟩

theorem graph_phase (r : ReturnsAt K e f o) (g : Corresponds D K K)
    (gi : Generator (Links K) e i) (di : D i j) : Generator (Links K) e j := by
  have d := r.source.diagonal.tests
  obtain ⟨b,de⟩ := (graph_iff r).mp g
  obtain ⟨v,s,iv⟩ := (generator_edge d).mp gi
  obtain ⟨u,dv⟩ := b.left v
  exact (generator_edge d).mpr ⟨u,(carry_star r.spine r.spine b de di dv).mp s,
    (b.edge di dv).mp iv⟩

theorem phase_options (r : ReturnsAt K e f o)
    (gi : Generator (Links K) e i) (gx : Generator (Links K) e x) :
    x=i ∨ Adjoint (Links K) e f i x := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have anc := d.1.geometry.anchor
  have m : Abelian (Links K) e f := fun {_ _ _} h => dilation_order p anc d.2 h
  have q := generator_phase p anc m gi
  obtain ⟨j,_,s,pair⟩ := phase_pair p anc m q
  rcases (pair x).mp ((phase_image_iff p anc).mpr (generator_phase p anc m gx)) with eq|eq
  · exact .inl eq
  obtain ⟨_,ij,_,neg⟩ := q
  have same := (Seed.moves p.incidence p.moves).cancel p.origin neg s
  exact .inr (eq.symm ▸ (same ▸ ij : Adjoint (Links K) e f i j))

theorem reflected_axis (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (g : Corresponds D (Entries F) (Entries F))
    (gi : Generator (Links (Entries F)) e i) (di : D i j)
    (ij : Adjoint (Links (Entries F)) e f i j) :
    ∀ {x y}, Radial (Links (Entries F)) e x → D x y → Adjoint (Links (Entries F)) e f x y := by
  have p := r.spine
  obtain ⟨d,de⟩ := (graph_iff r).mp g
  obtain ⟨b,be⟩ := (graph_iff r).mp (g.chain (mirror_graph r).1)
  have h : Chain D (Twin (Links (Entries F)) e f) i i :=
    ⟨j,di,adjoint_motion p (ij.reverse p)⟩
  intro x y rx dx
  obtain ⟨z,yz⟩ := adjoint_exists p (push_radial p d de dx rx)
  have same := fixed_axis F r s b be gi h rx ⟨y,dx,adjoint_motion p yz⟩
  exact same.symm ▸ yz.reverse p

theorem axis_action (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (g : Corresponds D (Entries F) (Entries F)) :
    (∀ {x y}, Radial (Links (Entries F)) e x → D x y → x=y) ∨
    (∀ {x y}, Radial (Links (Entries F)) e x → D x y → Adjoint (Links (Entries F)) e f x y) := by
  obtain ⟨d,de⟩ := (graph_iff r).mp g
  obtain ⟨x,t⟩ := (centre_loop F r).mp (axis_roots F r s).1
  have gi := (loop_iff F r x e).mp t
  obtain ⟨j,di⟩ := d.left (F x e)
  rcases phase_options r gi (graph_phase r g gi di) with eq|ij
  · exact .inl (fixed_axis F r s d de gi (eq ▸ di))
  exact .inr (reflected_axis F r s g gi di ij)

#print axioms graph_iff
#print axioms mirror_graph
#print axioms graph_phase
#print axioms phase_options
#print axioms reflected_axis
#print axioms axis_action
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
