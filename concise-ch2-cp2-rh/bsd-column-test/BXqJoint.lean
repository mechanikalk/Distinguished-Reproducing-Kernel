import BXqAlternative
import BXqLink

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

/-- All observations use the same retained prime outside the
    requested exclusion. The jumps are in the uncut totals. -/
def BXqWitness (Q : X → X → Prop) (e o A B h E t : X) : Prop :=
  ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
    BXqGrid Q e o A B h p ∧ BXqLink Q e o (BUCoeff Q e o A B h) E p ∧
    BSpRed Q e o (BUCoeff Q e o A B h) p ∧ BLjPair Q e o (BUCoeff Q e o A B h) E p

theorem bxq_joint (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hE : rc_count Q e o E) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k) (ha : rc_count Q e o a) :
    BXqWitness Q e o A B h E t ∨ BXqSpike Q e o (BUCoeff Q e o A B h) k a := by
  obtain ⟨b,hb,nb,all⟩ := bv_join w (bv_keep ht nt) (bxq_link w hA hB mask nh hE)
  rcases bxq_alternative w hA hB mask nh hb nb hk ha with ⟨p,hp,pb,choice⟩|spike
  · obtain ⟨pt,ph,grid,link⟩ := all p hp pb
    have red := choice.elim (bxq_zero w (bu_reading w hA hB mask).1 hp grid) (fun r => r)
    exact .inl ⟨p,hp,pt,ph,grid,link,red,link.1.mp red⟩
  exact .inr spike

/-- A single eventual bound already forces the joint witness. -/
theorem bxq_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hE : rc_count Q e o E) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k) (ok : BEAfter Q e o (BUCoeff Q e o A B h) e k) :
    BXqWitness Q e o A B h E t := by
  obtain ⟨a,ha,bound⟩ := ok
  refine (bxq_joint w hA hB mask nh hE ht nt hk ha).resolve_right ?_
  rintro ⟨n,x,r,v,hn,nn,an',read,sq,kr,bad⟩
  exact bad (be_read w (bound n x hn nn an' read) am_one_left sq kr)

#print axioms BXqWitness
#print axioms bxq_joint
#print axioms bxq_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
