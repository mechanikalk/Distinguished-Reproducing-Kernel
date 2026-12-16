import ReadingObservation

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
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A test for one column y. An observation is allowed if it has no
   recurrent pair of readings at a point outside this column. No point
   realizing the observation is required. -/
def Compatible (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) (y : X) :=
  ∃ U, Source Q e U ∧ ∀ z, ¬ Q y z → ¬ Observed Q e A U z

def Contacts (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) :=
  ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    Compatible Q e A x ∨ Compatible Q e A y

theorem compatible_realized (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (fill : Filled Q e)
    (ry : Radial Q e y) (rx : Radial Q e x) (yx : Q y x) (c : Compatible Q e A y) :
    ∃ U, Source Q e U ∧ Intersects Q e U x ∧ ∀ z, Intersects Q e U z → z=x := by
  obtain ⟨U,src,veto⟩ := c
  have p := m₀.panel
  have one (z : X) (hz : Intersects Q e U z) : z=x := by
    have rz := map_end_axis m₀ src.2.2 src.2.1 ((intersection_iff m₀ src.2.1 src.2.2).mp hz)
    apply p.moves.axis_stable p.reflection rz rx
    intro ne
    have miss : ¬ Q y z := fun edge =>
      ne (p.moves.radial_neighbor p.reflection p.incidence.rays ry rz rx edge yx)
    exact veto z miss ((observed_iff h g ab m₀ src).mpr hz)
  obtain ⟨z,hit⟩ := fill U src
  exact ⟨U,src,one z hit ▸ hit,one⟩

theorem realized_compatible (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (set : Settled Q e)
    (yx : Q y x) (v : Continuity.Realized Q e x) : Compatible Q e A y := by
  obtain ⟨U,src,w⟩ := v
  obtain ⟨k,_,one⟩ := settled_point m₀ set src
  refine ⟨U,src,?_⟩
  intro z miss a
  have eq := (one z ((observed_iff h g ab m₀ src).mp a)).trans (one x w).symm
  exact miss (eq.symm ▸ yx)

theorem contact_cover (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (fill : Filled Q e) (keep : Contacts Q e A) :
    Continuity.Cover Q e ∧ OneSource Q e := by
  have one {x y} (rx : Radial Q e x) (ry : Radial Q e y) (edge : Q x y) :
      (Continuity.Realized Q e x ∨ Continuity.Realized Q e y) ∧ OneSource Q e := by
    rcases keep x y rx ry edge with cx|cy
    · obtain ⟨U,src,hy,u⟩ := compatible_realized h g ab m₀ fill rx ry edge cx
      exact ⟨.inr ⟨_,src,hy⟩,U,src,_,hy,u⟩
    obtain ⟨U,src,hx,u⟩ := compatible_realized h g ab m₀ fill ry rx (h.spine.symmetric edge) cy
    exact ⟨.inl ⟨_,src,hx⟩,U,src,_,hx,u⟩
  obtain ⟨_,v,_,rv,_,ve⟩ := h.anchor
  exact ⟨fun _ _ rx ry d => (one rx ry d).1,(one rv (.inl rfl) ve).2⟩

theorem cover_contacts (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i)
    (cov : Continuity.Cover Q e) (set : Settled Q e) : Contacts Q e A := by
  intro x y rx ry edge
  rcases cov x y rx ry edge with a|b
  · exact .inr (realized_compatible h g ab m₀ set (h.spine.symmetric edge) a)
  exact .inl (realized_compatible h g ab m₀ set edge b)

#print axioms Compatible
#print axioms Contacts
#print axioms compatible_realized
#print axioms realized_compatible
#print axioms contact_cover
#print axioms cover_contacts
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
