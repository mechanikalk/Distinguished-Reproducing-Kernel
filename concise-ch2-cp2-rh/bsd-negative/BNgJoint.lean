import BNgCell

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

/-- The very same loss at p² is nonzero on all these layers.
    It already suffices for both asymptotic lower bounds. -/
theorem bng_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (steps : BPySteps Q e o A B h p i C F G)
    (read : BARead Q e o A B p F c r)
    (hb : rc_count Q e o b) (cb : IntrinsicSum Q c b s) (cover : Within Q e o p s)
    (ii : am_mul Q e o i i l) (bb : am_mul Q e o b b k)
    (lk : IntrinsicSum Q l k t) (small : Smaller Q e o t p)
    (pp : am_mul Q e o p p q) (ji : Within Q e o j i)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j H) :
    BUIndependent Q e o A B i ∧
    (∀ a x u, BClLoss Q e o H q a x u → ¬ SameRow Q u o) ∧
    (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ b, rc_count Q e o b → ∃ m c a v r s, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
        Within Q e o b m ∧ BClLoss Q e o H m r s c ∧ am_mul Q e o m m a ∧
        am_mul Q e o k c v ∧ Within Q e o a v) ∧
    (∀ l, rc_count Q e o l → ∃ b, rc_count Q e o b ∧
      ∀ m r s c y, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o b m →
        BClLoss Q e o H m r s c → am_mul Q e o l m y → Within Q e o y c) := by
  have picked := (bpy_chain w hA hB mask nh steps).1
  have hq := count_mul w hp.1 hp.1 pp
  have nq := aq_live w pp hp.2.1 hp.2.1
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (show BUCoeff Q e o A B h e e from bu_start am_refl am_refl) path
  have hit : ∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d q ∧
      H d x ∧ Smaller Q e o x o := by
    rcases bng_cell w hA hB mask nh hp keep steps read hb cb cover ii bb lk small pp ji path with
      ⟨x,px,neg⟩|⟨y,qy,neg⟩
    · exact ⟨p,x,hp.1,hp.2.1,divisor_within w hp.1 nq ⟨p,hp.1,pp⟩,px,neg⟩
    exact ⟨q,y,hq,nq,bo_inside w,qy,neg⟩
  refine ⟨⟨C,(bv_forget w picked).1⟩,fun _ _ _ loss => (bng_cut w data unit hq nq loss).mpr hit,?_⟩
  obtain ⟨d,x,hd,nd,_,dx,neg⟩ := hit
  have both := bng_growth w hA hB mask nh path
  exact ⟨both.1.mp ⟨d,x,hd,nd,dx,neg⟩,both.2.mp ⟨d,x,hd,nd,dx,neg⟩⟩

#print axioms bng_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
