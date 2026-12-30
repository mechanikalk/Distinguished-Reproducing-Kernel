import BZdCells
import BZdLarge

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

/-- The middle difference from v sits between the two actual marked
    contributions. The same v, marks, depth and direction apply to all
    smaller replacement primes. No bound on the square of p is imposed. -/
def BZdPair (Q : X → X → Prop) (e o A B r : X) (F G : X → X → Prop) : Prop :=
  ∀ n m c x j d t u y l, rc_count Q e o n → BSpAvoid Q e o r n →
    BZdCross Q e o n m c x j d t u y l (BSpRough Q e o r G) →
    ∀ p a v, CountPrime Q e o p → rc_count Q e o a → am_mul Q e o p a t → am_mul Q e o n a v →
      ∃ z E g z₂ l₂, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n z ∧
        BZcChange Q e o v n E (BSpRough Q e o r G) ∧ IntrinsicSum Q z E x ∧
        am_mul Q e o j E g ∧ Smaller Q e o o g ∧
        BZdCells Q e o A B n p v u z₂ F G ∧
        IntrinsicSum Q z z₂ y ∧ am_mul Q e o j z₂ l₂ ∧ Within Q e o g l₂ ∧
        ∀ q s, CountPrime Q e o q → Smaller Q e o q p → ¬ CountDvd Q e o q v →
          ¬ CountDvd Q e o q r → am_mul Q e o q v s →
          ∃ z₁ l₁, BZdCells Q e o A B n q v s z₁ F G ∧
            am_mul Q e o j z₁ l₁ ∧ Smaller Q e o l₁ g

theorem bzd_pair (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (marks : BZbMarks Q e o A B h r F G) : BZdPair Q e o A B r F G := by
  rintro n m c x j d t u y l hn clean ⟨_,_,_,_,first,_,loss⟩ p a v hp ha pa nv
  have ct := bzd_clean w hn first
  have cv : BSpAvoid Q e o r v := by
    intro q hq qv
    rcases count_euclid w hq hn ha nv qv with qn|qa
    · exact clean q hq qn
    exact ct q hq (cd_trans w qa ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩)
  obtain ⟨_,fresh,pv,z,E,g,z₂,l₂,base,change,zE,jE,pos,lost,add,j₂,lower,all⟩ :=
    loss p a v hp ha pa nv
  have hv := count_mul w hn ha nv
  have cells := bzd_cells w data one fac marks hn hp hv fresh pv (ct p hp ⟨a,ha,pa⟩) cv lost
  refine ⟨z,E,g,z₂,l₂,bsx_scan (fun _ _ => bsx_scan (fun _ _ => bzc_clean cv)) base,
    change,zE,jE,pos,cells,add,j₂,lower,?_⟩
  intro q s hq qp miss skip qs
  obtain ⟨z₁,_,l₁,_,other,_,j₁,less⟩ := all q s hq qp miss qs
  exact ⟨z₁,l₁,bzd_cells w data one fac marks hn hq hv miss qs skip cv other,j₁,less⟩

#print axioms BZdPair
#print axioms bzd_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
