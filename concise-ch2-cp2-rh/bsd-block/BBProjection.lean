import BBSection
import BBUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- One frame suffices for the rational equation, every residue cell, and every
    prime direction at every index. All rows satisfying these edges with the unit
    at the origin of the prime steps give the same depth tests. -/
def BBProjection (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h : X) : Prop :=
  (∀ x y, ZRational Q e o x → ZRational Q e o y →
    (BUPoint Q e o A B x y ↔ BBSection Q e o f K L A B x y o)) ∧
  (∀ p t, BBHit Q e o f K L A B p t ↔ BUHit Q e o A B p t) ∧
  (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
    (∃ a, BBLabel Q e o f K L A B p a) ∧
    ∀ a, BBLabel Q e o f K L A B p a ↔ BUCoeff Q e o A B h p a) ∧
  BBEdges Q e o h (BBLabel Q e o f K L A B) (BUCoeff Q e o A B h) ∧
  ∀ F, BOData Q e o F → F e e → BBEdges Q e o h (BBLabel Q e o f K L A B) F →
    BOAgree Q e o F (BUCoeff Q e o A B h) ∧
      ∀ j, rc_count Q e o j → (BOFades Q e o F j ↔ BOFades Q e o (BUCoeff Q e o A B h) j)

theorem bb_projection (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h) :
    BBProjection Q e o f K L A B h := by
  have law := bu_law w hA hB hh
  have data := bu_data w law
  have supply : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      ∃ a, BBLabel Q e o f K L A B p a := by
    intro p hp keep
    obtain ⟨a,fa⟩ := data.1 p hp.1 hp.2.1
    exact ⟨a,(bb_label w kc lc hA hB hh hp keep).mpr fa⟩
  have edges : BBEdges Q e o h (BBLabel Q e o f K L A B) (BUCoeff Q e o A B h) := by
    intro p m n x y z hp hm _ pm nx my stride
    refine ⟨fun ph => bu_omit w law hp ph ⟨m,hm,pm⟩ nx,?_⟩
    intro keep a label
    exact be_column_multiple w law hp keep ((bb_label w kc lc hA hB hh hp keep).mp label)
      hm pm nx my stride
  refine ⟨fun _ _ => bb_point w kc lc,fun _ _ => bb_hit w kc lc,
    fun p hp keep => ⟨supply p hp keep,fun _ => bb_label w kc lc hA hB hh hp keep⟩,edges,?_⟩
  intro F out one rule
  have same := bb_unique w out data one (bu_start am_refl am_refl) supply rule edges
  refine ⟨same,?_⟩
  intro j hj
  obtain ⟨G,path⟩ := bo_supply (F := BUCoeff Q e o A B h) hj
  exact (bo_replace w out data same path am_refl).trans
    (bo_replace w data data (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl) path am_refl).symm

/-- Reflect the first input of the compact table, then take the same
    reciprocal as in the selected pair, including its blank value. -/
def BBReflect (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (x y t : X) : Prop :=
  ∃ u z, IntrinsicSum Q x u o ∧ K u y z ∧ ac_recip Q e o z t

theorem bb_reflect (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (x y t : X) :
    BBReflect Q e o K x y t ↔ ac_partner Q e o x y t := by
  constructor
  · rintro ⟨u,z,xu,cell,inv⟩
    exact (ac_dual_iff w xu ((kc _ _ _).mp cell)).mpr inv
  intro partner
  obtain ⟨u,xu,_⟩ := (an_group w).inverse x
  obtain ⟨z,cell,_⟩ := (ac_total w u y).1
  exact ⟨u,z,xu,(kc _ _ _).mpr cell,(ac_dual_iff w xu cell).mp partner⟩

#print axioms BBProjection
#print axioms bb_projection
#print axioms BBReflect
#print axioms bb_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
