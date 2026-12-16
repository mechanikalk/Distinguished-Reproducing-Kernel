import ContactTable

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

namespace Contact
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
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

open Common (Restrict)

/- The countable decision consequence of the earlier law applies to
   every proper incidence passing the tests. -/
theorem decisions (h : Test Q e f) (proper : ¬ ∀ x y, Q x y) (bits : Nat → Bool) :
    (∀ n, bits n=false) ∨ ¬ (∀ n, bits n=false) := by
  obtain ⟨_,_,_,law⟩ := (Contact.criterion Q).mp ⟨h,proper⟩
  exact Repeat.obstruction law bits

theorem only_collapsed (h : Test Q e f)
    (failure : ¬ ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ¬ (∀ n, bits n=false)) :
    ∀ x y, x=y ∧ Q x y := by
  apply (collapse_iff h).mp
  rintro ⟨o,b⟩
  exact failure (decisions h (fun all => b.1.1 o (all o o)))

/- Exact equivalence at the unmarked level, keeping the necessity
   of the non-universal test explicit. -/
theorem exists_iff :
    (∃ (Y : Type) (R : Y → Y → Prop) (a b : Y),
      Test R a b ∧ (¬ ∀ u v, R u v)) ↔
    (∃ (Y : Type) (T : Y → Y → Y → Prop) (a b c : Y), Repeat.Law T a b c) := by
  constructor
  · rintro ⟨Y,R,a,b,h⟩
    obtain ⟨c,T,_,q⟩ := (Contact.criterion R).mp h
    exact ⟨Y,T,a,b,c,q⟩
  rintro ⟨Y,T,a,b,c,q⟩
  exact ⟨Y,Links T,a,b,(Contact.criterion _).mpr ⟨c,T,fun _ _ => Iff.rfl,q⟩⟩

#print axioms decisions
#print axioms only_collapsed
#print axioms exists_iff

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
