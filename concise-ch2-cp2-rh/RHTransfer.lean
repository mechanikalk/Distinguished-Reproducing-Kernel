import RHImageSum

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

variable {S T : X → Prop} {R H : X → X → Prop} {W : X → X → X} {V : X → X}

/-- Finite sums on these edges cannot have a nonzero fixed vector.
    Omissions and repetitions are harmless for this implication. -/
theorem lifted_fixed (w : rw_marked Q e o f M D P) (laws : LevelLaws Q e o S R)
    (A : X → X → X → Prop) (edge : ∀ x y a, A x y a → S x ∧ CoverStep Q e S x y)
    (V : X → X)
    (fixed : ∀ z, S z → (¬ SameRow Q z o) →
      ∃ y, Incoming Q e o A V z y ∧ SameRow Q (V z) y) :
    ∀ z, S z → (¬ SameRow Q z o) → SameRow Q (V z) o := by
  refine laws.2.2.2.2.2 (fun z => SameRow Q (V z) o) ?_
  intro z sz nz ih
  obtain ⟨y,sum,vy⟩ := fixed z sz nz
  exact am_trans vy (incoming_zero w sum (fun x a h => ih x (edge x z a h).1 (edge x z a h).2))

/-- Every complete row exists. The forward fixed equation on the
    nonzero walk holds exactly for the zero vector on that domain. -/
theorem exact_shift_iff (w : rw_marked Q e o f M D P) (laws : LevelLaws Q e o S R)
    (scalar : ∀ x z, S x → CoverStep Q e S x z → Aligned Q e (W x z)) (V : X → X) :
    (∀ z, S z → (¬ SameRow Q z o) →
      ∃ y, ImageSum Q e o S W V z (fun x => S x ∧ CoverStep Q e S x z) y ∧ SameRow Q (V z) y) ↔
    ∀ z, S z → (¬ SameRow Q z o) → SameRow Q (V z) o := by
  constructor
  · intro fixed
    refine lifted_fixed w laws (fun x u a => S x ∧ CoverStep Q e S x u ∧ a = W x u)
      (fun _ _ _ h => ⟨h.1,h.2.1⟩) V ?_
    intro z sz nz
    obtain ⟨y,sum,vy⟩ := fixed z sz nz
    exact ⟨y,exact_incoming sum,vy⟩
  intro zero z sz nz
  obtain ⟨y,sum⟩ := image_sum_total (W := W) w (laws.2.2.2.2.1 z sz nz) V z
    (fun x a => scalar x z a.1 a.2)
  refine ⟨y,sum,am_trans (zero z sz nz) (am_rev (incoming_zero w (exact_incoming sum) ?_))⟩
  rintro x _ ⟨sx,⟨A,B,_,_,p,ex,_⟩,_⟩
  exact zero x sx (mark_live w p ex)

/-- Only the domain of the weights is specified. Neither a grading nor
    a list of incoming primes is part of the statement. -/
def TransferLaws (Q : X → X → Prop) (e o : X) (S : X → Prop) : Prop :=
  (∀ (A : X → X → X → Prop), (∀ x y a, A x y a → S x ∧ CoverStep Q e S x y) →
    ∀ V : X → X, (∀ z, S z → (¬ SameRow Q z o) →
      ∃ y, Incoming Q e o A V z y ∧ SameRow Q (V z) y) →
      ∀ z, S z → (¬ SameRow Q z o) → SameRow Q (V z) o) ∧
  ∀ (W : X → X → X), (∀ x z, S x → CoverStep Q e S x z → Aligned Q e (W x z)) →
    ∀ V : X → X,
    (∀ z, S z → (¬ SameRow Q z o) →
      ∃ y, ImageSum Q e o S W V z (fun x => S x ∧ CoverStep Q e S x z) y) ∧
    (∀ z u v, (∀ x t, S x → S t → SameImage Q e S x t →
      SameRow Q (W x z) (W t z) ∧ SameRow Q (V x) (V t)) →
      ImageSum Q e o S W V z (fun x => S x ∧ CoverStep Q e S x z) u →
      ImageSum Q e o S W V z (fun x => S x ∧ CoverStep Q e S x z) v → SameRow Q u v) ∧
    ((∀ z, S z → (¬ SameRow Q z o) →
      ∃ y, ImageSum Q e o S W V z (fun x => S x ∧ CoverStep Q e S x z) y ∧ SameRow Q (V z) y) ↔
      ∀ z, S z → (¬ SameRow Q z o) → SameRow Q (V z) o)

theorem transfer_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) : TransferLaws Q e o (Walk M H o) := by
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := (depth_laws w pin hi h).1
  have eq := (number_layers w pin hi h).2.2.1
  exact ⟨lifted_fixed w laws,fun W scalar V =>
    ⟨fun z sz nz => image_sum_total (W := W) w (laws.2.2.2.2.1 z sz nz) V z
      (fun x a => scalar x z a.1 a.2),fun _ _ _ => image_sum_unique w pin hi eq,
      exact_shift_iff w laws scalar V⟩⟩

/-- The walk and the scalar operations come from the same frame. -/
theorem transfer_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f M H, pmx_map Q M ∧ M o e ∧ rw_step Q e f M ∧ RootMotion Q e H ∧
      TransferLaws Q e o (Walk M H o) := by
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  obtain ⟨H,root⟩ := root_exists w
  exact ⟨e,o,f,M,H,w.2.1,w.2.2.1,w.2.2.2.2.2.2.1,root,transfer_laws w pin root⟩

#print axioms lifted_fixed
#print axioms exact_shift_iff
#print axioms transfer_laws
#print axioms transfer_from_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
