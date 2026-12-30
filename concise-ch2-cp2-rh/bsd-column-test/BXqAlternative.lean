import BXqPeaks
import BXqSpike
import BXqTransfer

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

/-- The signed total of the original row crosses the indicated bound. -/
def BXqSpike (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (k a : X) : Prop :=
  ∃ n x r v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o a n ∧
    BOTotal Q e o F n x ∧ am_mul Q e o n n r ∧ am_mul Q e o k r v ∧ ¬ Box Q e o x v

/-- The cut row is only used on the finite segment through the peak.
    Failure of its bound gives an actual violation on the original row. -/
theorem bxq_alternative (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hk : rc_count Q e o k) (ha : rc_count Q e o a) :
    (∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p b ∧
      ((∃ x, BUCoeff Q e o A B h p x ∧ SameRow Q x o) ∨
        BSpRed Q e o (BUCoeff Q e o A B h) p)) ∨
    BXqSpike Q e o (BUCoeff Q e o A B h) k a := by
  obtain ⟨c,hc,pad⟩ := bxq_pad w (bu_reading w hA hB mask).1 hk ha
  obtain ⟨l,hl,trans⟩ := bxq_transfer w hA hB mask hb nb hc
  rcases bxq_either w hA hB mask nh hb nb l hl a ha with col|⟨m,x,r,y,z,hm,nm,_,read,mm,lr,yr,zx⟩
  · exact .inl col
  have fail : ¬ BXqBudget Q e o (BUCoeff Q e o A B h) m c := by
    intro test
    have box := be_read w (trans m test m x hm nm (bo_inside w) read) am_one_left mm lr
    exact read_no_back w ⟨r,count_mul w hm hm mm,aq_live w mm nm nm,yr⟩
      (within_trans w zx (bk_upper w box))
  obtain ⟨n,u,s,v,hn,nn,an',_,obs,sq,kr,bad⟩ := pad m hm fail
  exact .inr ⟨n,u,s,v,hn,nn,an',obs,sq,kr,bad⟩

#print axioms BXqSpike
#print axioms bxq_alternative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
