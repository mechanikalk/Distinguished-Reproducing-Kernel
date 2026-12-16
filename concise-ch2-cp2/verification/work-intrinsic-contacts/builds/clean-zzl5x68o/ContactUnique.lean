import ContactSolution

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

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Compare the actual input graphs even if neither carrier was
   equipped with a representative of its incidence involution. -/
theorem unique_comparisons {T : Y → Y → Y → Prop} (w : Conditions K e f o)
    (v : Conditions T l m p) :
    ∃ G : X → Y → Prop, (∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧
      ∀ x y z a b c, G x a → G y b → G z c → (K x y z ↔ T a b c) := by
  obtain ⟨s,_,closed,whole,_⟩ := reproduce w
  obtain ⟨t,_,close',whole',_⟩ := reproduce v
  obtain ⟨F,left,right,match'⟩ := compact_unique closed whole close' whole'
  let G (x : X) (a : Y) := ∃ u v, F u v ∧ u.point=x ∧ v.point=a
  refine ⟨G,?_,?_,?_⟩
  · intro x
    obtain ⟨u,rfl⟩ := s.onto x
    obtain ⟨v,h⟩ := left u
    exact ⟨v.point,_,_,h,rfl,rfl⟩
  · intro a
    obtain ⟨v,rfl⟩ := t.onto a
    obtain ⟨u,h⟩ := right v
    exact ⟨u.point,_,_,h,rfl,rfl⟩
  rintro x y z a b c ⟨u,u',du,rfl,rfl⟩ ⟨v,v',dv,rfl,rfl⟩ ⟨r,r',dr,rfl,rfl⟩
  exact match' u v r u' v' r' du dv dr

theorem unique_outputs {F : X → X → X} {J : Y → Y → Y}
    (a : Conditions (Entries F) e f o) (b : Conditions (Entries J) l m p) :
    ∃ G : X → Y → Prop, (∀ x, ∃ p, G x p) ∧ (∀ p, ∃ x, G x p) ∧
      ∀ x y p q, G x p → G y q →
        (∀ z t, G z t → (F x y=z ↔ J p q=t)) ∧
        G (F x y) (J p q) ∧
        (∀ z, G z (J p q) → z=F x y) ∧ ∀ t, G (F x y) t → t=J p q := by
  obtain ⟨G,lft,rgt,all⟩ := unique_comparisons a b
  refine ⟨G,lft,rgt,?_⟩
  intro x y p q xp yq
  have g (z t) (v : G z t) : F x y=z ↔ J p q=t := all _ _ _ _ _ _ xp yq v
  obtain ⟨t,ft⟩ := lft (F x y)
  exact ⟨g,((g _ _ ft).mp rfl).symm ▸ ft,fun z hz => ((g z _ hz).mpr rfl).symm,
    fun v hv => ((g _ v hv).mp rfl).symm⟩

#print axioms unique_comparisons
#print axioms unique_outputs
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
