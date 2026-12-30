import BYnDirect
import BYnMarked
import BRcCorners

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

/-- One chain, one family of corners, one layer. Every prime appearing
    in any allowed product uses that family and gives the actual trace.
    The last equivalence identifies exactly what the signed test asks. -/
def BYnJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ d s t, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BRcGap Q e o A B h d s t ∧
      (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYnSide Q e o (BUCoeff Q e o A B h) G i t)) ∧
      ∀ i q C, IntrinsicSum Q e e q →
        (BUChain Q e o A B i C ↔
          ∃ r F R b l G, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ BRcGap Q e o A B h d s r ∧
            BCuCorners Q e o A B i C F R ∧ BCuList Q e o A B b R ∧
            IntrinsicSum Q b e l ∧ rpow_at Q e o q i l ∧ BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
            (∀ j u p, BRcProduct Q e o r j u → CountPrime Q e o p → CountDvd Q e o p u →
              BPySteps Q e o A B h p i C F G ∧ BCuGrid Q e o A B h l R p ∧
              ∀ x, BCuTrace Q e o A B l R p x ↔ BUCoeff Q e o A B h p x) ∧
            BYnForce Q e o (BUCoeff Q e o A B h) G i r s ∧
            (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYnMarked Q e o A B h i r C F G))

theorem byn_joint (w : rw_marked Q e o f M D P) (core : BYnCore Q e o) : BYnJoint Q e o := by
  intro A B h hA hB mask nh
  obtain ⟨d,s,t,hd,nd,ds,ht,nt,gap,force⟩ := core A B h hA hB mask nh
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine ⟨d,s,t,hd,nd,ds,ht,nt,gap,?_,?_⟩
  · intro i G path
    exact byn_side w hA hB hh hd nd ds gap path ht nt (force t gap i G path)
  intro i q C two
  constructor
  · intro chain
    obtain ⟨r,hr,nr,more,F,R,b,l,G,corners,marks,bl,pow,path,all⟩ :=
      (brc_corners w hA hB mask nh ht nt gap two).mp chain
    have bound := force r more i G path
    have test := byn_side w hA hB hh hd nd ds more path hr nr bound
    refine ⟨r,F,R,b,l,G,hr,nr,more,corners,marks,bl,pow,path,?_,bound,
      byn_marked w hA hB mask nh hr nr more ?_ test⟩
    · intro j u p prod hp pu
      obtain ⟨steps,grid,trace,_⟩ := all j u p prod hp pu
      exact ⟨steps,grid,trace⟩
    intro p hp pr
    have one := (brc_power w hp pr (rpow_one w (cd_axis w hp.1))).2 (am_one_live w)
    exact (all e p p one hp (cd_self w hp.1)).1
  rintro ⟨r,_,_,_,_,_,hr,nr,_,_,_,_,_,_,all,_⟩
  obtain ⟨p,hp,pr,_⟩ := bce_prime w hr nr (count_one w)
  have one := (brc_power w hp pr (rpow_one w (cd_axis w hp.1))).2 (am_one_live w)
  exact (bv_forget w (bpy_chain w hA hB mask nh (all e p p one hp (cd_self w hp.1)).1).1).1

#print axioms BYnJoint
#print axioms byn_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
