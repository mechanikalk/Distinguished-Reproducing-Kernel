import BOrAccess
import BOrForward
import BOrBackward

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

/-- Keep one equation and one coefficient. Existence of an observation
    passing the weighted test at each late ordinate already forces the
    same test uniformly over all columns and spacings. -/
theorem bor_criterion (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F)
    (test : BORepeat Q e o (BUCoeff Q e o A B h) j H) :
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
        Within Q e o b c → ∃ p a n v x g z,
          BOrLoss Q e o A B h F G c p a n ∧ BKAt Q e o H n p v ∧
          am_mul Q e o p v x ∧ am_mul Q e o k x g ∧ am_mul Q e o n n z ∧ Box Q e o g z) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c p a n v x g z,
        rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
        rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o n →
        CountDivision Q e o p n c a → BKAt Q e o H n p v →
        am_mul Q e o p v x → am_mul Q e o k x g → am_mul Q e o n n z → Box Q e o g z) := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src test).2
  have small := bcv_first w hA hB mask nh test
  have eq : BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOThin Q e o H := bo_replace w src src
    (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl) test am_refl
  have sample : (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c p a n v x g z,
        rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
        rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o n →
        CountDivision Q e o p n c a → BKAt Q e o H n p v →
        am_mul Q e o p v x → am_mul Q e o k x g → am_mul Q e o n n z → Box Q e o g z) →
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
        Within Q e o b c → ∃ p a n v x g z,
          BOrLoss Q e o A B h F G c p a n ∧ BKAt Q e o H n p v ∧
          am_mul Q e o p v x ∧ am_mul Q e o k x g ∧ am_mul Q e o n n z ∧ Box Q e o g z := by
    intro all k hk nk
    obtain ⟨b,hb,late⟩ := all k hk nk
    obtain ⟨l,hl,access⟩ := bor_access w hA hB mask nh path list
    obtain ⟨r,hr,both⟩ := bb_middle_after w hb hl
    refine ⟨r,hr,?_⟩
    intro c hc nc rc
    obtain ⟨bc,lc,_⟩ := both c rc
    obtain ⟨p,a,n,_,loss⟩ := access c o hc nc lc (rc_null am_refl)
    have hp := loss.1
    have hn := loss.2.2.1
    obtain ⟨v,obs⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
    obtain ⟨x,pv,_⟩ := am_total w (cd_axis w hp.1) v
    obtain ⟨g,kx,_⟩ := am_total w (cd_axis w hk) x
    obtain ⟨z,_,nn⟩ := cd_mul w hn hn
    exact ⟨p,a,n,v,x,g,z,loss,obs,pv,kx,nn,
      late c p a n v x g z hc nc bc hp.1 hp.2.1 hn loss.2.2.2.1 obs pv kx nn⟩
  exact ⟨⟨fun fade => sample (bor_forward w data small (eq.mp fade)),
      fun hit => eq.mpr (bor_backward w data small hit)⟩,
    ⟨fun fade => bor_forward w data small (eq.mp fade),
      fun all => eq.mpr (bor_backward w data small (sample all))⟩⟩

#print axioms bor_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
