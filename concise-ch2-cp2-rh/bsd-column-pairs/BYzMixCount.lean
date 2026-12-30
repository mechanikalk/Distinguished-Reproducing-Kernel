import BYzMixGrid
import BYzMixTally
import BYzColumnRoot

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

/-- At each label the selected part of the difference grid is a
    rectangle. Its count is the product of the two ordinate counts. -/
theorem byz_mix_count (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (hb : Whole Q e o b)
    (sq : am_mul Q e o p p m) (bd : IntrinsicSum Q b d a) (dt : BVAt Q e o p d t)
    (table : BCvTable Q e o p m C (BYzDiff Q e o p t)) (read : CountRead Q e o C m s i) :
    BYzSum Q e o p (BYzProd Q e o (BYzRoot Q e o p a) (BYzRoot Q e o p b)) s := by
  have src := byz_range w hp ha
  refine byz_tally w hp.1 (bcv_labels w hp sq src) ?_ read
  intro l hl lp V piece c j scan
  obtain ⟨r,W,_,xs,left⟩ := (byz_root w hp ha).1 l hl
  obtain ⟨u,Y,_,ys,right⟩ := (byz_root w hp hb).1 l hl
  refine ⟨r,u,⟨W,_,xs,left⟩,⟨Y,_,ys,right⟩,bcv_rectangle w hp sq xs ys ?_ left right scan⟩
  intro h x y hh nh hm cell
  have hy : rc_count Q e o y := by
    obtain ⟨_,_,div⟩ := cell
    exact div.1
  have label := piece h hh nh hm
  have pair := table h x y hh nh hm cell
  constructor
  · intro hit
    obtain ⟨ch,_,_,x',_,other,xl⟩ := label.mp hit
    have first := src.2.2 x' x l l xl (bq_cell_unique w hp.1 other cell am_refl).1 am_refl
    exact ⟨first,(byz_mix_shift w hp hy bd dt first).mp (pair.mp ch)⟩
  rintro ⟨xl,yl⟩
  exact label.mpr ⟨pair.mpr ((byz_mix_shift w hp hy bd dt xl).mpr yl),hl,lp,x,y,cell,xl⟩

#print axioms byz_mix_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
