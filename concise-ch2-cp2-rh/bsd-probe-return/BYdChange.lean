import BYdCell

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

/-- The original square comparison on the *difference* between
    two signed outputs, with a single fixed cell inserted. -/
def BYdChange (Q : X → X → Prop) (e o A B p i : X) (F G : X → X → Prop)
    (x y : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ n u v z, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → BMvRead Q e o A B p i F G n u →
        BMvRead Q e o A B p i (BVInsert Q F x y) G n v →
          IntrinsicSum Q v z u → BEBox Q e o k e n z

/-- A cut at any surviving cell gives exactly the square test on
    the same layer. This implication works even at small primes. -/
theorem byd_change (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p m) (scan : CountRead Q e o (BVLeft Q e o A B p F) m c r)
    (cell : BVCell Q e o p x y t) (seen : BQSeen Q e o (BVLeft Q e o A B p F) m t) :
    BYdChange Q e o A B p i F G x y ↔ BOThin Q e o G := by
  have read : BARead Q e o A B p F c r := ⟨m,pp,scan⟩
  have stride := bk_stride w data hp.1 hp.2.1
  constructor
  · intro small
    refine bsl_stride w data hp.1 hp.2.1 ((be_after w).mpr ?_)
    intro k hk nk
    obtain ⟨b,hb,tail⟩ := small k hk nk
    refine ⟨b,hb,?_⟩
    intro n z hn nn bn atp
    obtain ⟨u,orig⟩ := (byd_supply w data hp hi read hn nn).1
    obtain ⟨⟨v,alt⟩,diff⟩ := byd_take w data hi hp hn nn atp pp scan cell seen orig
    exact tail n u v z hn nn bn orig alt (diff v alt)
  intro thin k hk nk
  obtain ⟨b,hb,tail⟩ := (be_after w).mp (be_forward_stride w data hp.1 hp.2.1 thin) k hk nk
  refine ⟨b,hb,?_⟩
  intro n u v z hn nn bn orig alt vz
  obtain ⟨l,atp⟩ := (bo_sum_data w (bo_sum_data w stride)).1 n hn nn
  have vl := (byd_take w data hi hp hn nn atp pp scan cell seen orig).2 v alt
  exact tail n z hn nn bn (bsm_end w atp ((an_group w).cancel vl vz am_refl))

#print axioms BYdChange
#print axioms byd_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
