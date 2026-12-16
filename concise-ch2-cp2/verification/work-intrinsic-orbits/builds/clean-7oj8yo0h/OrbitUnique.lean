import OrbitBetween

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

namespace OrbitTest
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


variable {F : X → X → X} {G : Y → Y → Y} {C E : X → Y → Prop} {m n p q' : Y}

/- Any two comparisons sharing a source differ by one target action.
   A bit and multiplier suffice even when both relations are multivalued. -/
theorem change_of_comparison (s : ReturnsAt (Entries G) l m n)
    (rows : PreservesRows G l n) (c : Between F G C) (h : Between F G E) :
    let P := Links (Entries G)
    ∃ b i, UnitFactor P l m b ∧ (∀ x p q, C x p → E x q → Acts P l m b i p q) ∧
      ∀ v j, UnitFactor P l m v →
        (∀ x p q, C x p → E x q → Acts P l m v j p q) → b=v ∧ i=j := by
  intro P
  obtain ⟨cover,b,i,hb,d⟩ := (action_iff G s rows).mp (target_action c h)
  refine ⟨b,i,hb,fun x p q xp xq => d p q ⟨x,xp,xq⟩,?_⟩
  intro v j hv k
  apply action_unique G s rows cover hb hv d
  rintro p q ⟨x,xp,xq⟩
  exact k x p q xp xq

theorem fixed_image_unique (r : ReturnsAt (Entries F) e f o)
    (s : ReturnsAt (Entries G) l m n) (c : Between F G C) (h : Between F G E)
    (fx : SymmetryTest.Fixed (Entries F) x) (cp : C x p) (hq : E x q') : p=q' := by
  have rx := (radial_iff_fixed F r x).mpr fun D g _ => fx D g
  have rp := ((relates_marks r s c).2.2 x p cp).mp rx
  have d := ReflectionTest.compare_edges F G C c.1 c.2.1 (fun _ _ _ _ _ _ => c.2.2)
  obtain ⟨y,cy⟩ := c.2.1 q'
  obtain rfl := fx _ (target_action (opposite_between h) (opposite_between c)) y ⟨q',hq,cy⟩
  exact (s.spine.axis rp (d.same_row cy cp)).symm

theorem send_fixed (r : ReturnsAt (Entries F) e f o)
    (s : ReturnsAt (Entries G) l m n) (c : Between F G C)
    (fx : SymmetryTest.Fixed (Entries F) x) (cp : C x p) :
    SymmetryTest.Fixed (Entries G) p :=
  fun _ g _ v => fixed_image_unique r s c (after_between c g) fx cp ⟨p,cp,v⟩

theorem canonical_fixed (a : Test F e f o) (b : Test G l m n) (x : X) :
    SymmetryTest.Fixed (Entries F) x ↔
      ∃ p, SymmetryTest.Fixed (Entries G) p ∧
        ∀ D, Between F G D → (∀ q, D x q ↔ p=q) ∧ (∀ y, D y p ↔ x=y) := by
  obtain ⟨C,c⟩ := between_exists a b
  have r := (ReflectionTest.local_iff F).mp a.1
  have s := (ReflectionTest.local_iff G).mp b.1
  constructor
  · intro fx
    obtain ⟨p,cp⟩ := c.1 x
    have fp := send_fixed r s c fx cp
    refine ⟨p,fp,?_⟩
    intro D h
    obtain ⟨q,xq⟩ := h.1 x
    obtain rfl := fixed_image_unique r s c h fx cp xq
    constructor
    · intro y
      exact ⟨fixed_image_unique r s c h fx cp,fun eq => eq ▸ xq⟩
    intro y
    exact ⟨fun yp => fixed_image_unique s r (opposite_between c) (opposite_between h)
      fp cp yp,fun eq => eq ▸ xq⟩
  rintro ⟨p,fp,h⟩
  exact send_fixed s r (opposite_between c) fp (((h C c).1 p).mpr rfl)

/- A baseline correspondence exists. Every other comparison has one
   ordered pair of relative parameters, and each such action gives a
   comparison back on the same two input tables. -/
theorem all_comparisons (a : Test F e f o) (b : Test G l m n) :
    let P := Links (Entries G)
    (∃ C, Between F G C) ∧
    (∀ C D, Between F G C → Between F G D →
      ∃ u i, UnitFactor P l m u ∧ (∀ x y z, C x y → D x z → Acts P l m u i y z) ∧
      ∀ v j, UnitFactor P l m v →
        (∀ x y z, C x y → D x z → Acts P l m v j y z) → u=v ∧ i=j) ∧
    (∀ C, Between F G C → ∀ u i, UnitFactor P l m u →
      Between F G (fun x y => ∃ z, C x z ∧ Acts P l m u i z y)) ∧
    ∀ x, SymmetryTest.Fixed (Entries F) x ↔
      ∃ y, SymmetryTest.Fixed (Entries G) y ∧
        ∀ D, Between F G D → (∀ z, D x z ↔ y=z) ∧ (∀ z, D z y ↔ x=z) := by
  have s := (ReflectionTest.local_iff G).mp b.1
  exact ⟨between_exists a b,fun _ _ => change_of_comparison s (two_cover G s (lift_two G s b.2)),
    fun _ c _ i h => after_between c (action s h i).1,canonical_fixed a b⟩

#print axioms change_of_comparison
#print axioms fixed_image_unique
#print axioms send_fixed
#print axioms canonical_fixed
#print axioms all_comparisons
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
