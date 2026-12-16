import RowAreaRule
import RowAreaBridge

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

variable {R₀ : X → X → X → X → Prop}

/-- The input of this test is just the relation and the unit mark.
    Neither a second axis nor a choice of blank representative occurs. -/
def rax_admits (Q : X → X → Prop) (e : X) (R₀ : X → X → X → X → Prop) :=
  ∀ o, Origin Q o → rax_rule Q e o R₀

/-- Both tables are read through contacts alone, using the same change.
    No scalar operations, determinant or exponent enter the test. -/
def rax_observe (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  ∃ R₀, rax_admits Q e R₀ ∧
    (∀ x y z, K x y z ↔ rf_value Q R₀ e x y z) ∧
    (∀ x y z, L x y z ↔ rf_partner Q R₀ e x y z)

theorem rax_admission (w : rw_marked Q e o f M D P) :
    rax_admits Q e R₀ ↔ raq_move Q e o R₀ := by
  refine ⟨fun h => rax_force w (h o (ra_origin w)),?_⟩
  intro r u ou
  obtain ⟨⟨t,proj,_,swap⟩,cycle⟩ := rax_rule_of_move w r
  refine ⟨⟨t,proj,?_,swap⟩,cycle⟩
  intro y v z h
  obtain ⟨a,b,_,m,s⟩ := r.2 h
  have bo := (am_zero w m).mpr (.inr ((am_is_zero w).mp ou))
  exact (an_group w).single s ((an_group w).reversible.zero ((am_is_zero w).mpr bo) v).2

/-- The admissible changes are unique as row maps, without requiring
    any representative to be returned twice. -/
theorem rax_unique (w : rw_marked Q e o f M D P)
    {R₁ : X → X → X → X → Prop} (r : rax_admits Q e R₀) (t : rax_admits Q e R₁)
    (m : R₀ x y v u) (n : R₁ x y v z) : SameRow Q u z :=
  rmv_unique w (((rax_admission w).mp r).2 m) (((rax_admission w).mp t).2 n)

theorem rax_formula (w : rw_marked Q e o f M D P) :
    rax_observe Q e K L ↔
      (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
      (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  constructor
  · rintro ⟨_,rule,k,l⟩
    have r := (rax_admission w).mp rule
    exact ⟨fun x y z => (k x y z).trans (raq_compact w r),
      fun x y z => (l x y z).trans (raq_partner w r)⟩
  rintro ⟨k,l⟩
  have r := raq_canonical w
  exact ⟨_,(rax_admission w).mpr r,fun x y z => (k x y z).trans (raq_compact w r).symm,
    fun x y z => (l x y z).trans (raq_partner w r).symm⟩

theorem rax_exists (w : rw_marked Q e o f M D P) :
    ∃ K L, rax_observe Q e K L :=
  ⟨_,_,rmv Q e o,(rax_admission w).mpr (raq_canonical w),fun _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl⟩

theorem rax_agree (w : rw_marked Q e o f M D P)
    {U₀ V₀ : X → X → X → Prop} (p : rax_observe Q e K L) (s : rax_observe Q e U₀ V₀) :
    (∀ x y z, K x y z ↔ U₀ x y z) ∧ (∀ x y z, L x y z ↔ V₀ x y z) := by
  obtain ⟨k,l⟩ := (rax_formula w).mp p
  obtain ⟨u,v⟩ := (rax_formula w).mp s
  exact ⟨fun x y z => (k x y z).trans (u x y z).symm,
    fun x y z => (l x y z).trans (v x y z).symm⟩

#print axioms rax_admits
#print axioms rax_observe
#print axioms rax_admission
#print axioms rax_unique
#print axioms rax_formula
#print axioms rax_exists
#print axioms rax_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
