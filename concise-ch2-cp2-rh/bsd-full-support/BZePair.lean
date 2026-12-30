import BZdModel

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

/-- Compare each replacement at the same deleted support. The observed
    middle difference and both signed losses belong to the original G. -/
def BZeAt (Q : X → X → Prop) (e o A B r n x j t u y p : X) (F G : X → X → Prop) : Prop :=
  ∀ a v, rc_count Q e o a → am_mul Q e o p a t → am_mul Q e o n a v →
    ∃ z E g z₂ l₂, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n z ∧
      BZcChange Q e o v n E G ∧ IntrinsicSum Q z E x ∧ am_mul Q e o j E g ∧
      Smaller Q e o o g ∧ BZdCells Q e o A B n p v u z₂ F G ∧
      IntrinsicSum Q z z₂ y ∧ am_mul Q e o j z₂ l₂ ∧ Within Q e o g l₂ ∧
      ∀ q s, CountPrime Q e o q → Smaller Q e o q p → ¬ CountDvd Q e o q v →
        ¬ CountDvd Q e o q r → am_mul Q e o q v s →
        ∃ z₁ y₁ l₁, BZdCells Q e o A B n q v s z₁ F G ∧
          BOTotal Q e o (BFsKeep Q o (BFsInside Q e o s) G) n y₁ ∧
          IntrinsicSum Q z z₁ y₁ ∧ am_mul Q e o j z₁ l₁ ∧ Smaller Q e o l₁ g

def BZePair (Q : X → X → Prop) (e o A B r : X) (F G : X → X → Prop) : Prop :=
  ∀ n m c x j d t u y l, rc_count Q e o n → BZdCross Q e o n m c x j d t u y l G →
    ∀ p, CountPrime Q e o p → CountDvd Q e o p t → ¬ CountDvd Q e o p r →
      BZeAt Q e o A B r n x j t u y p F G

theorem bze_cells (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (marks : BZbMarks Q e o A B h r F G) (hn : rc_count Q e o n)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (fresh : ¬ CountDvd Q e o p v)
    (pv : am_mul Q e o p v u) (skip : ¬ CountDvd Q e o p r)
    (lost : BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)
      (BFsKeep Q o (BFsInside Q e o u) G)) n z) :
    BZdCells Q e o A B n p v u z F G := by
  obtain ⟨_,c,d,a,read,pa,ca,_⟩ := marks p hp skip
  exact ⟨lost,c,d,a,read,pa,ca,bzd_square w data one fac hn hp hv fresh pv pa lost⟩

theorem bze_pair (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (marks : BZbMarks Q e o A B h r F G) : BZePair Q e o A B r F G := by
  rintro n m c x j d t u y l hn ⟨_,_,_,_,_,_,loss⟩ p hp _ skip a v ha pa nv
  obtain ⟨_,fresh,pv,z,E,g,z₂,l₂,base,change,zE,jE,pos,lost,add,j₂,lower,all⟩ :=
    loss p a v hp ha pa nv
  have hv := count_mul w hn ha nv
  have cells := bze_cells w data one fac marks hn hp hv fresh pv skip lost
  refine ⟨z,E,g,z₂,l₂,base,change,zE,jE,pos,cells,add,j₂,lower,?_⟩
  intro q s hq qp miss allow qs
  obtain ⟨z₁,y₁,l₁,total,other,zy,j₁,less⟩ := all q s hq qp miss qs
  exact ⟨z₁,y₁,l₁,bze_cells w data one fac marks hn hq hv miss qs allow other,
    total,zy,j₁,less⟩

#print axioms BZeAt
#print axioms BZePair
#print axioms bze_cells
#print axioms bze_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
