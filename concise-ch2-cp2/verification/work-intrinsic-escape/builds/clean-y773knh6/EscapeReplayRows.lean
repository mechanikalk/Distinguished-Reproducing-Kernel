import EscapeEdge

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Escape
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Every run now reproduces all labelled entries of one original
   column, including every output label. -/
theorem all_rows (r : ReturnsAt K e f o) (m : Fibres.Meets (Links K) e f)
    (run : PairedRun (Links K) e f U) :
    ∃ x, Radial (Links K) e x ∧ Intersects (Links K) e U x ∧
      ∀ y a, ReplyAt K e U y a ↔ K y x a := by
  have d := r.source.diagonal.tests
  obtain ⟨x,hit,only⟩ := exact_hit d m run
  refine ⟨x,run_radial d run hit,hit,?_⟩
  intro y a
  exact ⟨fun ⟨_,h,t⟩ => only _ h ▸ t,fun k => ⟨x,hit,k⟩⟩

theorem all_values (r : ReturnsAt K e f o) (m : Fibres.Meets (Links K) e f)
    (y : X) (U : X → X → Prop) (run : PairedRun (Links K) e f U) :
    ∃ b, ∀ c, ReplyAt K e U y c ↔ b=c := by
  obtain ⟨x,_,_,column⟩ := all_rows r m run
  obtain ⟨a,v⟩ := table_value r y x
  exact ⟨a,fun c => (column y c).trans
    ⟨fun t => datum_functional r.datum _ _ _ _ v t,fun eq => eq ▸ v⟩⟩

theorem replay_of_hit (r : ReturnsAt K e f o) (m : Fibres.Meets (Links K) e f)
    (h : ∃ U, PairedRun (Links K) e f U ∧ Intersects (Links K) e U x) (y : X) :
    Replayed K e f y x := by
  obtain ⟨U,run,g⟩ := h
  obtain ⟨a,v⟩ := table_value r y x
  exact ⟨⟨_,_,run,v,x,g,v⟩,all_values r m y⟩

theorem edge_iff (r : ReturnsAt K e f o) :
    EdgeReturn K e f ↔ Fibres.Meets (Links K) e f := by
  refine ⟨force_meets r,?_⟩
  intro m x y rx ry edge
  rcases m.2.1 x y rx ry edge with hx|hy
  · exact .inr (replay_of_hit r m hx y)
  exact .inl (replay_of_hit r m hy x)

/- Only one successful row is needed if all other edge outputs are
   available. No uniqueness condition is placed on the other rows. -/
theorem single_iff (r : ReturnsAt K e f o) :
    let P := Links K
    EdgeReturn K e f ↔
      (∃ y x, Radial P e y ∧ Radial P e x ∧ P y x ∧ Replayed K e f y x) ∧
      ∀ a b, Radial P e a → Radial P e b → P a b →
        ∃ U c, PairedRun P e f U ∧
          ((K a b c ∧ ReplyAt K e U a c) ∨ (K b a c ∧ ReplyAt K e U b c)) := by
  intro P
  have d := r.source.diagonal.tests
  have g := d.1.geometry
  constructor
  · intro h
    obtain ⟨_,v,_,rv,_,ve⟩ := g.anchor
    have re : Radial P e e := .inl rfl
    constructor
    · rcases h v e rv re ve with a|a
      · exact ⟨v,e,rv,re,ve,a⟩
      exact ⟨e,v,re,rv,g.spine.symmetric ve,a⟩
    intro a b ra rb edge
    rcases h a b ra rb edge with ⟨⟨U,c,s,k,u⟩,_⟩|⟨⟨U,c,s,k,u⟩,_⟩
    · exact ⟨U,c,s,.inl ⟨k,u⟩⟩
    exact ⟨U,c,s,.inr ⟨k,u⟩⟩
  rintro ⟨⟨y,x,ry,rx,edge,rep⟩,hits⟩
  obtain ⟨exist,unit⟩ := from_one_row r ry rx edge rep
  apply (edge_iff r).mpr
  refine ⟨exist,?_,unit⟩
  intro a b ra rb ab
  obtain ⟨U,c,s,v⟩ := hits a b ra rb ab
  rcases v with ⟨k,z,t,l⟩|⟨k,z,t,l⟩
  · exact .inr ⟨U,s,same_entry r rb ra ab s t k l ▸ t⟩
  exact .inl ⟨U,s,same_entry r ra rb (g.spine.symmetric ab) s t k l ▸ t⟩

#print axioms all_rows
#print axioms all_values
#print axioms replay_of_hit
#print axioms edge_iff
#print axioms single_iff
end Escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
