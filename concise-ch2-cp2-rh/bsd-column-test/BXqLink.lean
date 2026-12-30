import BXqGrid
import BLjPrime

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

/-- A single prime and a single first negative power control every
    layer through E. Each first negative is at most one step later. -/
def BXqLink (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (E p : X) : Prop :=
  (BSpRed Q e o F p ↔ BLjPair Q e o F E p) ∧
  ∀ i G, BORepeat Q e o F i G → Within Q e o i E →
    (BSpRed Q e o F p ↔ BSpRed Q e o G p) ∧
      ∀ a b, rc_count Q e o a → IntrinsicSum Q a e b →
        BXqFirst Q e o F p a → BXqFirst Q e o G p b

theorem bxq_link (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) (hE : rc_count Q e o E) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ BXqGrid Q e o A B h p ∧
      BXqLink Q e o (BUCoeff Q e o A B h) E p) := by
  have data := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have start : Within Q e o o E :=
    ⟨E,hE,((an_group w).reversible.toProbeSum.zero (ra_origin w) E).1⟩
  refine bv_map (blj_tail w hA hB mask nh hE) ?_
  rintro p hp ⟨keep,back⟩
  have pair : BSpRed Q e o (BUCoeff Q e o A B h) p →
      BLjPair Q e o (BUCoeff Q e o A B h) E p :=
    blj_pair w data one hp
      (fun _ _ step le _ _ jl pos => (back _ _ step le _ _ jl pos).2) (bo_begin am_refl)
  refine ⟨keep,bxq_grid w hA hB mask hp keep,⟨pair,
    fun seen => blj_all w seen o _ (bo_begin am_refl) start⟩,?_⟩
  intro i G path iE
  refine ⟨⟨fun red => blj_all w (pair red) i G path iE,bsp_earlier w data one hp path⟩,?_⟩
  rintro a b ha ab ⟨_,j,d,x,_,_,ja,pd,dx,neg,_⟩
  refine (blj_first w (bo_layer w data path).2 (bk_unit w one path) hp
    (rc_succ ha ab)).resolve_left ?_
  intro clear
  exact blj_conflict w ((back i G path iE a b ab clear).2 j d x pd ja dx) neg

#print axioms BXqLink
#print axioms bxq_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
