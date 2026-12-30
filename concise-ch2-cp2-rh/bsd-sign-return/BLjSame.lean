import BLjPrime
import BFrFraction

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

/-- Read both the occupied column and the resulting cancellation
    at a single endpoint fixed before all the layers. -/
theorem blj_same (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hp : CountPrime Q e o p)
    (pair : BLjPair Q e o (BUCoeff Q e o A B h) E p) :
    BSpSame Q e o (BUCoeff Q e o A B h) E p ∧
    ∃ j d, rpow_at Q e o p j d ∧ ¬ SameRow Q j o ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
        (∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o d m →
          (∃ a x c, BClLoss Q e o G m a x c) ∧
          ∀ a x c, BClLoss Q e o G m a x c → ¬ SameRow Q c o) ∧
        ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
          ¬ SameRow Q v o ∧ BClOften Q e o G u v := by
  refine ⟨blj_all w pair,?_⟩
  obtain ⟨k,j,l,d,b,_,hk,kj,jl,pd,db,pb,_,_,_,_,all⟩ := pair
  have nl := roc_live w (rc_succ hk kj) jl
  have hd := bmo_count w hp.1 pd
  have nd := bmo_live w hp.2.1 pd
  have hb := bmo_count w hp.1 pb
  have nb := bmo_live w hp.2.1 pb
  have le := divisor_within w hd nb ⟨p,hp.1,aq_comm w db (cd_axis w hd)⟩
  refine ⟨l,b,pb,nl,?_⟩
  intro i G path iE
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have hit : ∃ a x, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o a b ∧
      G a x ∧ Smaller Q e o x o := by
    rcases (all i G path iE).2.1 with ⟨x,dx,neg,_⟩|⟨_,x,bx,neg,_⟩
    · exact ⟨d,x,hd,nd,le,dx,neg⟩
    exact ⟨b,x,hb,nb,bo_inside w,bx,neg⟩
  obtain ⟨a,x,ha,na,ab,ax,neg⟩ := hit
  refine ⟨?_,(bfr_fraction w hA hB mask nh path).mp ⟨a,x,ha,na,ax,neg⟩⟩
  intro m hm nm bm
  exact ⟨bcl_exact w data hm nm,fun _ _ _ loss =>
    (bng_cut w data one hm nm loss).mpr ⟨a,x,ha,na,within_trans w ab bm,ax,neg⟩⟩

#print axioms blj_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
