import RangeUniform
import RangeBits


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S T : X → Prop} {q g i' j' : X} {n : Nat}

/-- A verified bit whose very same label is present at the first step
    and in every nonempty radially closed fixed state. -/
def Early (K : X → X → X → Prop) (P : Prop) : Prop :=
  ∃ x, Growth.Stage K 1 x ∧ ReadsBit K P x ∧ AtUnit K x ∧
    ∀ S : X → Prop, Fixed K S → S x

theorem early_iff (law : ReturnsAt K e f o) (P : Prop) :
    Early K P ↔ P := by
  constructor
  · rintro ⟨_,_,read,unit,_⟩
    exact read.2.mpr unit
  intro hp
  obtain ⟨x,hx,r,u⟩ := (early_bit law P).mpr hp
  exact ⟨x,hx,r,u,fun _ fix => contains law fix 1 x ⟨x,hx,reflexive law x⟩⟩

theorem record_early (P : Prop) (h : P) :
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T → Early T P := by
  intro Y T w
  obtain ⟨_,_,_,law⟩ := comparison_one.mp w
  exact (early_iff law P).mpr h

theorem early_unique (law : ReturnsAt K e f o) :
    Early K (Unique K) ↔ ∀ z, SquareValue (Links K) e f z →
      ∃ m, Mark (Links K) e m ∧ NormBelow (Links K) e f z m :=
  (early_iff law _).trans (unique_bound law)

/-- The unit, the change in radius and the least fixed set have
    descriptions using just the relation. Uniqueness is characterized
    here, with no assumption that the comparison has that property. -/
theorem recovery (whole : WholeComparison K) :
    (∃ e, (∃ x, (∀ y, Precedes K x y) ∧ K x x e) ∧
      ∀ d, (∃ x, (∀ y, Precedes K x y) ∧ K x x d) → d=e) ∧
    (∀ m d, K m m d → Precedes K m d ∧ ¬ Precedes K d m ∧
      ∀ S, (∀ z, Growth.Step K S z → Precedes K z d) ↔ (∀ x, S x → Precedes K x m)) ∧
    Fixed K (Generated K) ∧ (∀ x, Generated K x ↔ ∀ S, Fixed K S → S x) ∧
    (Unique K ↔ ∀ S : X → Prop, (∃ y, S y) → (∀ x, Growth.Step K S x ↔ S x) →
      ∀ x, Hull K S x) ∧
    (∀ P : Prop, Early K P ↔ P) := by
  obtain ⟨e,f,o,law⟩ := comparison_one.mp whole
  exact ⟨⟨e,(read_unit law).mpr rfl,fun _ => (read_unit law).mp⟩,
    fun _ _ row => ⟨(inflation law row).1,(inflation law row).2,fun _ => transport law row⟩,
    generated_fixed law,fun _ => generated_iff law,unique_raw law,early_iff law⟩

#print axioms Early
#print axioms early_iff
#print axioms record_early
#print axioms early_unique
#print axioms recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
