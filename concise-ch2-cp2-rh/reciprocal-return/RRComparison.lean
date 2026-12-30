import RRDirect
import RHCutSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- Compare with the compact reading only after constructing the
    weights. Finite sections have one sum row. The two predicates of
    the associated cut are unique pointwise on the recovered axis. -/
def RRComparison (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) : Prop :=
  (∀ n, ro_positive Q e o n → (∃ c, K n n c) ∧ ∀ c, K n n c →
    (∃ d a, am_mul Q e o n n d ∧ IntrinsicSum Q e d a ∧
      am_star Q e o a a ∧ hs_cube Q e o a c) ∧
    (∀ m r, ro_positive Q e o m → K m m r → SameRow Q c r → SameRow Q n m) ∧
    (∀ k j t, RRWeight Q e o n k j t ↔ CutWeight Q e o K k j c t) ∧
    (∀ k a b t, IntrinsicSum Q k e a → IntrinsicSum Q a e b →
      RRWeight Q e o n k o t → ∃ y, rpow_at Q e o n b y ∧ am_mul Q e o y t e)) ∧
  ∀ k j, rc_count Q e o k → rc_count Q e o j →
    (∀ n, rc_count Q e o n → ∃ s, CutSum Q e o K k j n s ∧
      ∀ m t, CutSum Q e o K k j m t → SameRow Q m n → SameRow Q t s) ∧
    (∀ i l n s, IntrinsicSum Q k e i → IntrinsicSum Q j e l → CutSum Q e o K k j n s →
      ∃ x y, CutSum Q e o K i j n x ∧ CutSum Q e o K k l n y ∧ IntrinsicSum Q x y s) ∧
    ∃ A B, LocatedCut Q e o A B ∧
      (∀ n s h, CutInterval Q e o K k j n s h → A s ∧ B h) ∧
      ∀ U V, LocatedCut Q e o U V →
        (∀ n s h, CutInterval Q e o K k j n s h → U s ∧ V h) →
        (∀ x, A x ↔ U x) ∧ (∀ x, B x ↔ V x)

theorem rr_comparison (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) : RRComparison Q e o K := by
  constructor
  · intro n pn
    obtain ⟨c,cc,_⟩ := (ac_total w n n).1
    refine ⟨⟨c,(kc n n c).mpr cc⟩,?_⟩
    intro d rd
    exact ⟨cut_read w kc pn rd,fun _ _ pm rm => cut_injective w kc pn pm rd rm,
      fun _ _ _ => rr_weight_read w kc pn rd,fun _ _ _ _ ka ab wt =>
        cut_dirichlet w kc pn rd ka ab ((rr_weight_read w kc pn rd).mp wt)⟩
  intro k j ck cj
  obtain ⟨A,B,cut,bounds⟩ := cut_exists w kc ck cj
  refine ⟨?_,fun _ _ _ _ => cut_split_sum w,A,B,cut,bounds,
    fun _ _ => cut_unique_value w kc ck cj cut bounds⟩
  intro n cn
  obtain ⟨s,sum⟩ := cut_total w kc ck cj cn
  exact ⟨s,sum,fun _ _ first => cut_unique w kc first sum⟩

#print axioms RRComparison
#print axioms rr_comparison

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
