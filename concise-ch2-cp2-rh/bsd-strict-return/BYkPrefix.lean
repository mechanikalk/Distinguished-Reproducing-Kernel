import BYkPole
import BYkMark
import BYjJoint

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

/-- An invisible mark fixes the output prefix for every trial. A tail
    bound on the first sums then fixes the input prefix of that trial. -/
def BYkPrefix (Q : X → X → Prop) (e o l : X) (G : X → X → Prop) (x y : X) : Prop :=
  (∀ p t, CountPrime Q e o p → Within Q e o p l → ¬ BVCell Q e o p x y t) ∧
  ∀ h R W, rc_count Q e o h → ¬ SameRow Q h o → BOData Q e o (BYjMark Q e o h x y) →
    BOData Q e o R → BOData Q e o W → BYkSplit Q e o G (BYjMark Q e o h x y) R W →
    ∀ n a, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n l → BODiv Q e o G n a →
      (∀ b, W n b → SameRow Q a b) ∧ (BCrSmall Q e o W → ∀ b, R n b → SameRow Q a b)

/-- One drop works through the entire requested prefix. It is chosen
    before the retained primes, the trial row and the error cutoffs. -/
theorem byk_prefix (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (old : BUClosed Q e o A B C) (live : BULive Q e o A B x) (free : BUFree Q e o A B C x)
    (hl : rc_count Q e o l) :
    ∃ z v, BUPoint Q e o A B z v ∧ ¬ Whole Q e o v ∧ BUSpan Q e o A B C x z ∧
      BUFree Q e o A B C z ∧ ¬ BUSpan Q e o A B C z x ∧ BYkPrefix Q e o l G z v := by
  obtain ⟨d,hd,nd,cover⟩ := count_common_multiple w hl
  obtain ⟨z,v,pt,nv,xz,fz,back,blank⟩ := byk_pole w hA hB mask nh old live free hd nd
  have miss : ∀ p t, CountPrime Q e o p → Within Q e o p l → ¬ BVCell Q e o p z v t :=
    fun p t hp pl => blank p t hp (cover p hp.1 hp.2.1 pl)
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have small := byk_first w hA hB mask nh (bo_more path ij)
  refine ⟨z,v,pt,nv,xz,fz,back,miss,?_⟩
  intro t R W ht nt coeff alt out split n a hn nn nl na
  refine ⟨fun _ => byk_early w data coeff alt split miss hn nn nl na,?_⟩
  intro fit b nb
  exact byk_mark w data small pt.2.1 nv ht nt coeff alt out split fit hn nn
    (fun q r hq qn => miss q r hq (within_trans w (divisor_within w hq.1 nn qn) nl)) na nb

#print axioms BYkPrefix
#print axioms byk_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
