import RHAnchorLevel
import RHAnchorSigned
import RHAnchorPattern

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- One equality class of either table is contained in a single
    equality class of the other table exactly at its zero cells. -/
theorem anchor_partner (s : rax_solution Q e K L) (x y : X) :
    Links L x y ↔ ∀ u v, (∃ z, L x y z ∧ L u v z) → ∃ t, K x y t ∧ K u v t := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨n,xn,_⟩ := (an_group w).inverse x
  have nx := an_swap w xn
  have pole : Links L x y ↔ Links K n y := by
    apply (act_links s x y).2.trans
    apply Iff.trans _ (act_links s n y).1.symm
    rcases act_dual s n x y o (ra_origin w) nx with ⟨a,b⟩|⟨a,b,_⟩
    · exact ⟨fun _ => a,fun _ => b⟩
    exact ⟨fun h => (b h).elim,fun h => (a h).elim⟩
  apply (pole.trans (anchor_flat w k l n y)).trans
  constructor
  · intro h u v hit
    obtain ⟨m,um,_⟩ := (an_group w).inverse u
    have same := h m v ((hs_shared_inverse w k l xn um).mpr hit)
    exact (hs_shared_inverse w k l nx (an_swap w um)).mpr same
  intro h u v hit
  obtain ⟨m,um,_⟩ := (an_group w).inverse u
  have same := h m v ((hs_shared_inverse w k l xn (an_swap w um)).mp hit)
  exact (hs_shared_inverse w k l nx um).mp same

theorem anchor_partner_level (s : rax_solution Q e K L) (x y : X) :
    Links L x y ↔ ∀ u v n m, (∃ z, L x y z ∧ L u v z) →
      hs_half L x n → hs_half L u m → ∃ z, L n y z ∧ L m v z := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have half (u v : X) := (hs_half_both s u v).symm.trans (hs_group_opposite w k l u v)
  apply (anchor_partner s x y).trans
  constructor
  · intro h u v n m hit xn um
    exact (hs_shared_inverse w k l (an_swap w ((half x n).mp xn))
      (an_swap w ((half u m).mp um))).mp (h u v hit)
  intro h u v hit
  obtain ⟨n,xn,_⟩ := (an_group w).inverse x
  obtain ⟨m,um,_⟩ := (an_group w).inverse u
  exact (hs_shared_inverse w k l (an_swap w xn) (an_swap w um)).mpr
    (h u v n m hit ((half x n).mpr xn) ((half u m).mpr um))

/-- Detect contacts without output names or a face designation. A
    cell qualifies when opposing the first argument preserves every
    coincidence with that cell. -/
def PatternContact (E : X → X → X → X → Prop) (x y : X) :=
  ∀ u v n m, E x y u v → PatternOpposite E x n → PatternOpposite E u m → E n y m v

theorem anchor_detect {E : X → X → X → X → Prop}
    (face : hs_face K) (cells : ∀ x y u v, E x y u v ↔ ∃ z, K x y z ∧ K u v z) :
    Equivalent (PatternContact E) (Links K) := by
  have level (x y : X) : Links K x y ↔
      ∀ u v n m, (∃ z, K x y z ∧ K u v z) → hs_half K x n → hs_half K u m →
        ∃ z, K n y z ∧ K m v z := by
    obtain ⟨_,s|s⟩ := hs_face_runs.mp face
    · exact anchor_level s x y
    exact anchor_partner_level s x y
  have half := anchor_opposite face cells
  intro x y
  apply Iff.trans _ (level x y).symm
  exact ⟨fun h u v n m hit xn um => (cells n y m v).mp
      (h u v n m ((cells x y u v).mpr hit) ((half x n).mpr xn) ((half u m).mpr um)),
    fun h u v n m hit xn um => (cells n y m v).mpr
      (h u v n m ((cells x y u v).mp hit) ((half x n).mp xn) ((half u m).mp um))⟩

/-- The only retained labels are the two input positions and the
    answer at one non-contact cell. Equality comparisons supply the
    entire relation used to read that answer. -/
theorem anchor_restore {E : X → X → X → X → Prop}
    (face : hs_face K) (cells : ∀ x y u v, E x y u v ↔ ∃ z, K x y z ∧ K u v z)
    (out : K x y z) (live : ¬ PatternContact E x y) :
    let T := PatternContact E
    let C := CellAction T (CalFirst (Contact.Agree T))
    let B := CellAction T (CalSecond (Contact.Agree T))
    let hit := ∃ t, T t t
    let A (u v p a : X) := (¬ hit ∧ C u v p a) ∨ (hit ∧ B u v p a)
    let D (u v p a : X) := (¬ hit ∧ B u v p a) ∨ (hit ∧ C u v p a)
    (∃ p, A x y p z) ∧ (∀ p, A x y p z ↔ hs_unit K p) ∧
    (∀ u v a, K u v a ↔ ∃ p, A x y p z ∧ A u v p a) ∧
    (∀ u v a, hs_mate K u v a ↔ ∃ p, A x y p z ∧ D u v p a) :=
  anchor_once face (anchor_detect face cells) out live

#print axioms anchor_partner
#print axioms anchor_partner_level
#print axioms PatternContact
#print axioms anchor_detect
#print axioms anchor_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
