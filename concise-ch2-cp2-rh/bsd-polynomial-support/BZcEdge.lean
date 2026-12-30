import BZcSign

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- The sign j belongs to the whole failing support. No individual
    prime is allowed to choose it again. -/
def BZcEdge (Q : X → X → Prop) (e o A B r : X) (F G : X → X → Prop) : Prop :=
  ∀ n m t x j, rc_count Q e o n → rc_count Q e o m → rc_count Q e o t →
    BSpAvoid Q e o r t → BZbLoss Q e o m n e t t x j G →
    ∀ p b, CountPrime Q e o p → CountDvd Q e o p t → am_mul Q e o p p b → Smaller Q e o n b →
      ∃ c d a y z l, BARead Q e o A B p F c d ∧ G p a ∧ IntrinsicSum Q c a p ∧
        ¬ SameRow Q c p ∧ BKAt Q e o (BFsKeep Q o (BFsInside Q e o t) G) n p y ∧
        BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)
          (BFsKeep Q o (BFsInside Q e o t) G)) n z ∧
        am_mul Q e o a y z ∧ am_mul Q e o j z l ∧ Smaller Q e o o l ∧
        ∀ u, rc_count Q e o u → Smaller Q e o u p → IntrinsicSum Q p u n →
          IntrinsicSum Q u e y ∧ (SameRow Q j m → Smaller Q e o c p) ∧
            (IntrinsicSum Q m j o → Smaller Q e o p c)

theorem bzc_edge (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e)
    (marks : BZbMarks Q e o A B h r F G) :
    BZcEdge Q e o A B r F G := by
  intro n m t x j hn hm ht clean loss p b hp pt pp nb
  obtain ⟨_,c,d,a,read,pa,ca,all⟩ := marks p hp (clean p hp pt)
  obtain ⟨_,_,drop⟩ := loss p hp pt
  obtain ⟨v,hv,pv⟩ := pt
  obtain ⟨_,_,_,_,z,l,_,obs,_,_,jz,pos⟩ := drop v v hv pv am_one_left
  obtain ⟨y,atY,ay⟩ := all t n b z ht ⟨v,hv,pv⟩ hn pp nb obs
  have ne : ¬ SameRow Q c p := by
    intro cp
    have ao := (an_group w).cancel ca ((rc_add_zero w am_refl).mpr cp) am_refl
    have zo := (am_zero w ay).mpr (.inl ao)
    have lo := (am_zero w jz).mpr (.inr zo)
    exact read_no_back w pos ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr lo⟩
  refine ⟨c,d,a,y,z,l,read,pa,ca,ne,atY,obs,ay,jz,pos,?_⟩
  intro u hu up pu
  have unit : BFsInside Q e o t e := fun q hq qe => (bsp_avoid_unit w e q hq qe qe).elim
  have uy := bk_single w (bfs_keep w data (bfs_inside w ht)) (.inl ⟨unit,one⟩)
    hp.1 hp.2.1 hu up pu atY
  exact ⟨uy,bzc_side w hm (data.2.1 p a hp.1 hp.2.1 pa) ca (rc_succ hu uy) ay jz pos⟩

#print axioms BZcEdge
#print axioms bzc_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
