import BYjPair
import BRootReturn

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

/-- A realized comparison already at the first step. The second
    point fails freeness although the initial span is empty. -/
def BYjStart (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ n B h x y a d t, IntrinsicSum Q e e n ∧ hs_cube Q e o n B ∧ Whole Q e o B ∧
    BUMask Q e o o B h ∧ ¬ SameRow Q h o ∧ am_mul Q e o n n d ∧ IntrinsicSum Q x n t ∧
    am_mul Q e o d t e ∧ IntrinsicSum Q n a o ∧
    BUPoint Q e o o B x y ∧ BUFree Q e o o B (fun _ => False) x ∧
    BUPoint Q e o o B a o ∧ ¬ BUFree Q e o o B (fun _ => False) a ∧
    BYjTwo Q e o o B h (fun _ => False) (fun _ _ => False) (BUCoeff Q e o o B h) x y a o

theorem byj_start (w : rw_marked Q e o f M D P) (root : BRootResult Q e o K L) :
    BYjStart Q e o := by
  obtain ⟨_,n,_,B,h,x,y,a,d,t,_,two,cube,_,mask,nh,nn,xn,dt,na,pt,free,hit,stop,_,apart,_⟩ :=
    root.2.2
  have hB := bp_whole_cube w (.inl (rc_succ (count_one w) two)) cube
  have list : BVList Q e o o B o (fun _ _ => False) := bv_empty am_refl
  refine ⟨n,B,h,x,y,a,d,t,two,cube,hB,mask,nh,nn,xn,dt,na,pt,free,hit,stop,?_⟩
  exact byj_two w (.inl (rc_null am_refl)) hB mask nh (bo_begin am_refl) list
    pt (fun _ _ no => no.elim) free hit (fun _ _ no => no.elim) stop apart

#print axioms BYjStart
#print axioms byj_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
