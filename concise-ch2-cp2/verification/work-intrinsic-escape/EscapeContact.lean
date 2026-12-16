import EscapeSingle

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

/- One realized contact with a single answer on that run. -/
def SingleContact (K : X → X → X → Prop) (e f : X) :=
  ∃ U y a b, PairedRun (Links K) e f U ∧ Radial (Links K) e y ∧
    ReplyAt K e U y a ∧ ConstantRow K a b ∧ ∀ t, ReplyAt K e U y t → t=a

theorem contact_iff (r : ReturnsAt K e f o) :
    let P := Links K
    SingleContact K e f ↔ (∃ i, Generator P e i) ∧
      ∀ z, Intersects P e (Basis.Still P e e) z → z=e := by
  intro P
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  constructor
  · rintro ⟨U,y,a,b,s,ry,⟨x,h,k⟩,row,one⟩
    have rx := run_radial d s h
    have edge : P y x := .inl ⟨a,b,k,row⟩
    have unique := one_contact r ry rx edge s k ⟨x,h,k⟩ one
    obtain ⟨i,gi,_⟩ := s
    exact ⟨⟨i,gi⟩,unique⟩
  rintro ⟨⟨i,gi⟩,u⟩
  obtain ⟨j,rfl⟩ := (flag_lift p).onto i
  have phase := phase_tests_iff.mpr ⟨flag_tests d,j,(flag_generator_iff d (flag_tests d) j).mpr gi⟩
  obtain ⟨U,run,hit⟩ := (run_hit d (east p)).mpr (phase_unit_realized phase)
  obtain ⟨_,v,_,rv,_,ve⟩ := d.1.geometry.anchor
  obtain ⟨a,b,k,row⟩ := (datum_links r.datum v e).mp ve
  have ans : ReplyAt K e U v a := ⟨e,hit,k⟩
  exact ⟨U,v,a,b,run,rv,ans,row,fun _ t => partial_row r u run t ans⟩

/- One answer somewhere for each run. One unambiguous contact overall.
   Every axial edge must recur with its original value in one direction. -/
theorem responses_iff (r : ReturnsAt K e f o) :
    let P := Links K
    EdgeReturn K e f ↔
      SingleContact K e f ∧
      (∀ U, PairedRun P e f U → ∃ x c, ReplyAt K e U x c) ∧
      ∀ x y, Radial P e x → Radial P e y → P x y →
        ∃ U c, PairedRun P e f U ∧
          ((K x y c ∧ ReplyAt K e U x c) ∨ (K y x c ∧ ReplyAt K e U y c)) := by
  intro P
  constructor
  · intro h
    obtain ⟨⟨y,x,ry,rx,edge,rep⟩,cells⟩ := (single_iff r).mp h
    obtain ⟨U,⟨i,gi,_⟩,_⟩ := reached r ry rx edge rep
    refine ⟨(contact_iff r).mpr ⟨⟨i,gi⟩,(force_meets r h).2.2⟩,?_,cells⟩
    intro V run
    obtain ⟨b,eq⟩ := rep.2 V run
    exact ⟨y,b,(eq b).mpr rfl⟩
  rintro ⟨one,total,cells⟩
  have s := r.source.diagonal.tests.1.geometry.spine
  apply (edge_iff r).mpr
  refine ⟨?_,?_,((contact_iff r).mp one).2⟩
  · intro U run
    obtain ⟨_,_,x,h,_⟩ := total U run
    exact ⟨_,h⟩
  intro x y rx ry edge
  obtain ⟨U,c,run,w⟩ := cells x y rx ry edge
  rcases w with ⟨k,z,t,l⟩|⟨k,z,t,l⟩
  · exact .inr ⟨U,run,same_entry r ry rx edge run t k l ▸ t⟩
  exact .inl ⟨U,run,same_entry r rx ry (s.symmetric edge) run t k l ▸ t⟩

#print axioms SingleContact
#print axioms contact_iff
#print axioms responses_iff
end Escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
