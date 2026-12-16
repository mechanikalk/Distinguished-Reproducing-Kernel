import FiniteSeparation
import FinitePrinter
import FiniteRule

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Escape

variable {P : Pt Extension → Pt Extension → Prop}

open Flow

/- At every cutoff the current sample is a centre. For each proposed
   permanent centre, one explicit sample ball is disjoint from its
   ball at every sufficiently late mark. -/
theorem finite_disjoint (eq : Equivalent Q P) :
    ∃ U, Printed P pe pe U ∧ FastGraph P pe U ∧ RealAxis.Compatible P pe U ∧
      (∀ j, Mark P pe j → ∃ z, RealAxis.Through P pe U j z ∧ U j z ∧
        ∀ k, Mark P pe k → Later P pe k j →
          ∀ x a, U k x → Radius P pe k a → Ball P pe x z a) ∧
      ∀ z, ∃ N : Nat, ∀ n : Nat, N ≤ n →
        ∃ x a, U (realPt (num n)) x ∧ Radius P pe (realPt (num n)) a ∧
          ¬ ∃ w, Ball P pe x w a ∧ Ball P pe z w a := by
  obtain ⟨U,pr,fast,vals⟩ := real_printer eq groundListing.decode
  have d := model_tests Extension
  have mob := twin_mobile (move_tests d eq) (gap_twin d eq (model_twin Extension))
  obtain ⟨i,gi,h⟩ := real_basic eq
  have m := on_turn mob ((generator_iff mob).mp gi)
  refine ⟨U,pr,fast,RealAxis.speed_compatible h m pr fast,?_,?_⟩
  · intro j mj
    obtain ⟨z,rz,uz,fit,good⟩ := RealAxis.prefix_centre h (real_spine eq) m pr fast mj
    exact ⟨z,⟨rz,good⟩,uz,fit⟩
  intro z
  obtain ⟨N,disjoint⟩ := eventually_disjoint eq groundListing.decode
    (groundListing.encode z.1.re) z (groundListing.back _).symm
  refine ⟨N,?_⟩
  intro n big
  obtain ⟨a,ra,none⟩ := disjoint n big
  exact ⟨_,a,vals n,ra,none⟩

theorem finite_failure (eq : Equivalent Q P) :
    (∃ U, Printed P pe pe U ∧ FastGraph P pe U ∧ RealAxis.Compatible P pe U ∧
      (∀ j, Mark P pe j → ∃ z, RealAxis.Through P pe U j z) ∧
      ∀ z, ∃ N : Nat, ∀ n : Nat, N ≤ n → ¬ RealAxis.Through P pe U (realPt (num n)) z) ∧
    ¬ RealAxis.FiniteCentres P pe := by
  obtain ⟨U,pr,fast,good,early,disjoint⟩ := finite_disjoint eq
  have through : ∀ j, Mark P pe j → ∃ z, RealAxis.Through P pe U j z := by
    intro j mj
    obtain ⟨z,h,_⟩ := early j mj
    exact ⟨z,h⟩
  have fail : ∀ z, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ¬ RealAxis.Through P pe U (realPt (num n)) z := by
    intro z
    obtain ⟨N,avoid⟩ := disjoint z
    refine ⟨N,?_⟩
    intro n big hit
    obtain ⟨x,a,sample,r,none⟩ := avoid n big
    have d := model_tests Extension
    have m := twin_mobile (move_tests d eq) (gap_twin d eq (model_twin Extension))
    have mn := mark_num eq n
    exact hit.2 _ _ mn mn x z a a (.inl sample) (.inr ⟨rfl,now m mn⟩) r r none
  refine ⟨⟨U,pr,fast,good,through,fail⟩,?_⟩
  intro all
  obtain ⟨z,hz⟩ := all U pr through
  obtain ⟨N,bad⟩ := fail z
  exact bad N (Nat.le_refl N) (hz _ (mark_num eq N))

#print axioms finite_disjoint
#print axioms finite_failure
end Escape
end Concise.FieldModel

