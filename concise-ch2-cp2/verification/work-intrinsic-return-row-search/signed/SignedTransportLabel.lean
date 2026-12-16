import SignedTransport
import SignedRecovery
import SignedFlipReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}

theorem hs_label_arithmetic (w : rw_marked Q e o f M D P) :
    (∀ a b, am_star Q e o a b ↔ hs_label Q e a e a ∧ hs_label Q e e a b) ∧
    (∀ a x y, am_mul Q e o a x y ↔ hs_label Q e a e a ∧
      ∀ t, ∃ b d c, hs_label Q e x t b ∧ hs_label Q e e b d ∧ hs_label Q e a d c ∧
        hs_label Q e y t c) := by
  constructor
  · intro a b
    refine (hs_pair_star w am_refl).trans ?_
    exact ⟨fun h => ⟨(hs_label_iff w).mp h.1,(hs_label_iff w).mp h.2⟩,
      fun h => ⟨(hs_label_iff w).mpr h.1,(hs_label_iff w).mpr h.2⟩⟩
  exact fun _ _ _ => hs_pair_action w am_refl (H := hs_label Q e) (fun _ _ _ => hs_label_iff w)

/-- Any two presentations producing the same two tables give identical
    families of tests. The unit mark is kept here. -/
theorem hs_transport_agree (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sol : rax_solution R e K L) :
    (∀ T, hs_transport Q T ↔ hs_transport R T) ∧
    (∀ x y a, ap_value Q e o x y a ↔ hs_label R e x y a) := by
  obtain ⟨o',f',M',D',P',w',left,right⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have pair (x y a : X) : ap_value Q e o x y a ↔ ap_value R e o' x y a :=
    hs_decode_unique w first second w' left right
  refine ⟨?_,fun x y a => (pair x y a).trans (hs_label_iff w')⟩
  intro T
  refine (hs_transport_iff w).trans (Iff.trans ?_ (hs_transport_iff w').symm)
  exact ⟨fun h x y a g => h x y a ((pair x y a).mpr g),
    fun h x y a g => h x y a ((pair x y a).mp g)⟩

/-- This includes every binary predicate, in particular tests on a
    single level, without naming the other face in the test itself. -/
theorem hs_transport_both (sol : rax_solution Q e K L) :
    ∀ T, hs_transport (Links K) T ↔ hs_transport (Links L) T := by
  obtain ⟨o,f,M,D,P,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have pair := hs_both_inputs sol
  exact fun T => ((hs_transport_agree w first second pair.1).1 T).symm.trans
    ((hs_transport_agree w first second pair.2).1 T)

#print axioms hs_label_arithmetic
#print axioms hs_transport_agree
#print axioms hs_transport_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
