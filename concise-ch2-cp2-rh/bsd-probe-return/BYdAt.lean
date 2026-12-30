import BYdRank
import BYdTest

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- All queries and all line constructions share p,n,u,z.
    The square test of each queried difference stays on the same G. -/
def BYdAt (Q : X → X → Prop) (e o A B h i : X) (G : X → X → Prop) (p : X) : Prop :=
  ∀ b k, rc_count Q e o b → rc_count Q e o k →
    ∃ n u z, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BMvRead Q e o A B p i (fun _ _ => False) G n u ∧
      BKAt Q e o G n p z ∧ ¬ Box Q e o z k ∧
      ∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r → BCeWide Q e o r p →
        (∀ x y, BCeIn Q e o r x y →
          (BYdHit Q e o A B p i G n u k x y ↔ BUPoint Q e o A B x y) ∧
          (BYdChange Q e o A B p i (fun _ _ => False) G x y ↔
            (BYdHit Q e o A B p i G n u k x y → BOFades Q e o (BUCoeff Q e o A B h) i))) ∧
        ∀ C t, BZkRead Q e o r C (BYdHit Q e o A B p i G n u k) t ↔
          BZkRead Q e o r C (BUPoint Q e o A B) t

theorem byd_at (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) : BYdAt Q e o A B h i G p := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  intro b k hb hk
  obtain ⟨n,u,z,hn,nn,bn,orig,atp,big⟩ := byd_late w hA hB mask nh path hp hb hk
  refine ⟨n,u,z,hn,nn,bn,orig,atp,big,?_⟩
  intro r hr ar br wide
  refine ⟨?_,byd_window w hA hB data hi hp hr ar br wide hn nn orig hk atp big⟩
  intro x y pair
  have eq := byd_hit w hA hB data hi hp hr ar br wide pair hn nn hk atp big orig
  have test := byd_test w hA hB mask path hp hr ar br wide pair
  exact ⟨eq,test.trans ⟨fun law hit => law (eq.mp hit),fun law pt => law (eq.mpr pt)⟩⟩

#print axioms BYdAt
#print axioms byd_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
