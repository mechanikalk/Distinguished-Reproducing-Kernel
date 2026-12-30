import BYzTests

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

/-- The cutoff precedes the split, both lists and the prime.
    The bound is on every successful marked output. -/
def BYzMarks (Q : X → X → Prop) (e o B h k : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
    ∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →
    ∀ F R, BCuList Q e o o B i F → BCuList Q e o o B j R →
    ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      BYyHit Q e o o B p k (fun x y => F x y ∨ R x y) G →
      ∀ a y z, BMvRead Q e o o B p k (fun x y => F x y ∨ R x y) G n a →
        am_mul Q e o m a y → am_mul Q e o n n z → Box Q e o y z

theorem byz_marks (w : rw_marked Q e o f M D P)
    (hB : Whole Q e o B) (mask : BUMask Q e o o B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o o B h) k G)
    (all : BYzAll Q e o B h k) : BYzMarks Q e o B h k G := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have hh := ((bu_mask w ho hB).2 h mask).1
  have hk := (bo_layer w (bu_reading w ho hB mask).1 path).1
  intro m hm nm
  obtain ⟨b,hb,late⟩ := all m hm nm
  refine ⟨b,hb,?_⟩
  intro n hn nn bn i j _ _ sum F R first second p hp keep hit a y z obs ma sq
  obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
  obtain ⟨H,right⟩ := bo_supply (F:=BUCoeff Q e o o B g) hk
  obtain ⟨_,_,_,_,_,_,_,_,force⟩ := byy_test w ho hB mask nh path hp keep ph right first second sum
  have out := (bo_layer w (bu_data w (bu_law w ho hB hg)) right).2
  obtain ⟨v,total⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  have av := (force hit).1 n a v hn nn obs total
  exact be_read w (late n hn nn bn p g H v hp keep ph right total)
    (am_move w ma am_refl av am_refl) sq am_one_left

/-- Independence forces witnesses of success under every replacement.
    One such witness already detects fading under the common bound. -/
theorem byz_meet (w : rw_marked Q e o f M D P)
    (hB : Whole Q e o B) (mask : BUMask Q e o o B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o o B h) k G)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j) (sum : IntrinsicSum Q i j k) :
    (BUIndependent Q e o o B k ∧ BOFades Q e o (BUCoeff Q e o o B h) k) ↔
      (∃ C D F R, BVPick Q e o o B i C F ∧ BVPick Q e o o B j D R ∧
        BYyChecks Q e o o B h i j k G C D F R) ∧ BYzMarks Q e o B h k G := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have rank := byy_rank w ho hB mask nh path hi hj sum
  constructor
  · rintro ⟨ind,fade⟩
    exact ⟨rank.mp ind,byz_marks w hB mask nh path ((byz_tests w hB mask nh path).2.mp fade)⟩
  rintro ⟨⟨C,D,F,R,left,right,checks⟩,bound⟩
  obtain ⟨p,hp,keep,hit⟩ := checks C D F R ⟨left,fun _ h => h,e,e,fun _ _ h => .inl h⟩
    ⟨right,fun _ h => h,e,e,fun _ _ h => .inl h⟩
  have first := bsg_marks w left
  have second := bsg_marks w right
  refine ⟨rank.mpr ⟨C,D,F,R,left,right,checks⟩,
    (byy_value w ho hB mask nh path first second sum hp keep hit).mp ?_⟩
  intro m hm nm
  obtain ⟨b,hb,late⟩ := bound m hm nm
  refine ⟨b,hb,?_⟩
  intro n a y z hn nn bn
  exact late n hn nn bn i j hi hj sum F R first second p hp keep hit a y z

#print axioms BYzMarks
#print axioms byz_marks
#print axioms byz_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
