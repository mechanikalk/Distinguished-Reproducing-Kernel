import ActionInput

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

namespace ActionFrame
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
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

variable {F : X → X → X}

variable {C : X → Prop}

/- A reported point is determined by its comparisons, before
   constructing any coordinate chart or assuming row separation.
   If a second representative is possible, change the left endpoint,
   the right endpoint, or both. One of those changes forces equality. -/
theorem endpoint_pin (g : PathEquation K e f o C) (p : Presents K e o v)
    (row : SameRow (Links K) v w) : w=v ∨ v=o := by
  obtain ⟨U,_,⟨a,b,l,h,q⟩,test⟩ := p
  have both (m : Left K e U o e v) (n : Partner K e v)
      (s : Links K v v)
      (u : ∀ a b, Left K e U o e a → Partner K e b → Links K a b → a=v ∨ b=v ∨ v=o) :
      w=v ∨ v=o := by
    have ww := (row w).mp (links_swap ((row v).mp s))
    rcases u w w (left_row g m row) (partner_row g n row) ww with r|r|r
    · exact .inl r
    · exact .inl r
    exact .inr r
  rcases test a b l h q with r|r|r
  · subst a
    rcases test w b (left_row g l row) h ((row b).mp q) with k|k|k
    · exact .inl k
    · subst b
      exact both l h q test
    exact .inr k
  · subst b
    rcases test a w l (partner_row g h row) (links_swap ((row a).mp (links_swap q))) with k|k|k
    · subst a
      exact both l h q test
    · exact .inl k
    exact .inr k
  exact .inr r

theorem zero_only (h : Focus K e o) (z : Origin (Links K) x) : x=o := by
  obtain ⟨_,_,⟨a,b,l,m,q⟩,test⟩ := in_place h ⟨x,zero_axis z,fun _ => Iff.rfl⟩
  rcases test a b l m q with r|r|r
  · exact (z b (r ▸ q)).elim
  · exact (z a (links_swap (r ▸ q))).elim
  exact r

theorem aligned_pin (h : Focus K e o) (g : PathEquation K e f o C)
    (vx : Aligned (Links K) e x) (row : SameRow (Links K) x y) : y=x := by
  rcases endpoint_pin g (in_place h vx) row with eq|eq
  · exact eq
  subst x
  exact zero_only h (fun z q => anchor h z ((row z).mpr q))

theorem distinct (h : Focus K e o) (g : PathEquation K e f o C) :
    DistinctAxis (Links K) e := by
  intro x y rx row
  exact aligned_pin h g ⟨x,rx,fun _ => Iff.rfl⟩ (fun z => (row z).symm)

theorem separates (h : Focus K e o) (g : PathEquation K e f o C) (sw : RawSwap K e f) :
    OrbitSeparated K e :=
  (focused_frame h sw).separated_of_distinct g (distinct h g)

#print axioms endpoint_pin
#print axioms zero_only
#print axioms aligned_pin
#print axioms distinct
#print axioms separates

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
