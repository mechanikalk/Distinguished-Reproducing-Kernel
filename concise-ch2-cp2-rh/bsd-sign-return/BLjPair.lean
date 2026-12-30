import BLjExtend
import BLjTail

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- First negative second differences along one column. Both candidate
    powers are fixed before choosing any layer or any representative. -/
def BLjPair (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (E p : X) : Prop :=
  ∃ k j l d b x, rc_count Q e o k ∧ IntrinsicSum Q k e j ∧ IntrinsicSum Q j e l ∧
    rpow_at Q e o p j d ∧ am_mul Q e o p d b ∧ rpow_at Q e o p l b ∧
    BLjClear Q e o F p k ∧ F d x ∧ Smaller Q e o x o ∧ BInJump Q e o F d x ∧
    ∀ i G, BORepeat Q e o F i G → Within Q e o i E →
      BLjClear Q e o G p k ∧
      ((∃ y, G d y ∧ Smaller Q e o y o ∧ BInJump Q e o G d y) ∨
       (BLjClear Q e o G p j ∧ ∃ y, G b y ∧ Smaller Q e o y o ∧ BInJump Q e o G b y)) ∧
      (BLjClear Q e o G p j →
        ∀ t H, BORepeat Q e o F t H → Within Q e o i t → BLjClear Q e o H p j)

/-- A sign seen at any depth, even beyond E, determines a pair of
    consecutive powers for the entire prefix through E. -/
theorem blj_pair (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (hp : CountPrime Q e o p)
    (back : ∀ i G, BORepeat Q e o F i G → Within Q e o i E →
      ∀ j l, IntrinsicSum Q j e l → BLjClear Q e o G p l → BLjClear Q e o F p j)
    (path : BORepeat Q e o F t H) (hit : BSpRed Q e o H p) :
    BLjPair Q e o F E p := by
  obtain ⟨a,u,v,pu,_,uv,neg⟩ := bsp_earlier w data one hp path hit
  obtain ⟨k,j,d,x,hk,kj,_,pd,dx,bad,clear⟩ :=
    (blj_first w data one hp (rpow_count pu)).resolve_left
      (fun pos => blj_conflict w (pos a u v pu (bo_inside w) uv) neg)
  obtain ⟨l,jl⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨b,_,db⟩ := cd_mul w hp.1 (bmo_count w hp.1 pd)
  have pb := rpow_succ pd jl db
  refine ⟨k,j,l,d,b,x,hk,kj,jl,pd,db,pb,clear,dx,bad,blj_jump w data one hp pd dx bad,?_⟩
  intro i G step le
  have first := blj_forward w data one hp step clear
  have stop : ¬ BLjClear Q e o G p l :=
    fun pos => blj_conflict w (back i G step le j l jl pos j d x pd (bo_inside w) dx) bad
  exact ⟨first,blj_two w (bo_layer w data step).2 (bk_unit w one step)
      hp kj jl pd pb first stop,
    fun next _ _ late it => blj_later w data one hp step late it next⟩

#print axioms BLjPair
#print axioms blj_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
