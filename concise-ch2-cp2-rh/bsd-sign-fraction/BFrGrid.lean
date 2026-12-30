import BFrFraction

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
variable {E₀ : X → Prop}

/-- Read N from the equation's own grid. The inequalities
    1 + p + i ≤ N + b and i² + b² < p force a nonzero loss by p²
    and both late bounds at each depth up to i. -/
theorem bfr_grid (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) (grid : BUCount Q e o A B p N)
    (ep : IntrinsicSum Q e p a) (ai : IntrinsicSum Q a i s)
    (hb : rc_count Q e o b) (Nb : IntrinsicSum Q N b t) (st : Within Q e o s t)
    (ii : am_mul Q e o i i J) (bb : am_mul Q e o b b E)
    (JE : IntrinsicSum Q J E l) (small : Smaller Q e o l p) (pp : am_mul Q e o p p q) :
    ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → Within Q e o j i →
    (∀ a x c, BClLoss Q e o H q a x c → ¬ SameRow Q c o) ∧
    ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
      ¬ SameRow Q v o ∧ BClOften Q e o H u v := by
  have law := bu_reading w hA hB mask
  have data := (bo_layer w law.1 path).2
  obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
  have eq := (law.2.2.2 i G path).2.2.1 p N a s x hp keep grid ep ai px
  have xb := be_skip w (an_swap w eq) (an_swap w Nb) st
  have hq := count_mul w hp.1 hp.1 pp
  have nq := aq_live w pp hp.2.1 hp.2.1
  have hit : ∃ d y, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d q ∧
      G d y ∧ Smaller Q e o y o := by
    rcases bng_square w hA hB mask path hp keep pp ii hb bb JE small px xb with neg|⟨y,qy,neg⟩
    · exact ⟨p,x,hp.1,hp.2.1,divisor_within w hp.1 nq ⟨p,hp.1,pp⟩,px,neg⟩
    exact ⟨q,y,hq,nq,bo_inside w,qy,neg⟩
  have one := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨r,z,c,loss⟩ := bcl_exact w data hq nq
  have nc := (bng_cut w data one hq nq loss).mpr hit
  exact fun _ _ earlier ji => bfr_earlier w hA hB mask nh path hq nq loss nc earlier ji

#print axioms bfr_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
