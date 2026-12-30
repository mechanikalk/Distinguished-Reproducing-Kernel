import BLjBasic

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

/-- Every nonnegative prefix remains nonnegative after any number
    of divisor passes, without a cutoff on the prime. -/
theorem blj_forward (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (hp : CountPrime Q e o p)
    (path : BORepeat Q e o F i G) (clear : BLjClear Q e o F p a) :
    BLjClear Q e o G p a := by
  refine (path (fun _ H => BOData Q e o H ∧ H e e ∧ BLjClear Q e o H p a)
    (fun _ _ => ⟨data,one,clear⟩) ?_).2.2
  rintro _ _ H ⟨src,unit,prior⟩ _
  have out := bo_repeat_data w src
  have start : BODiv Q e o H e e := bo_initial w (cd_self w (count_one w)) unit
  refine ⟨out,start,?_⟩
  intro k d x pow ka dx
  refine rpow_induct pow (fun j b => ∀ y, Within Q e o j a →
    BODiv Q e o H b y → rc_count Q e o y) ?_ ?_ x ka dx
  · intro _ b _ be y _ by'
    exact count_move w (count_one w)
      (out.2.2 e b e y (count_one w) (am_one_live w) (am_rev be) start by')
  intro j l b c pb ih jl bc y la cy
  have pc := rpow_succ pb jl bc
  obtain ⟨u,bu⟩ := out.1 b (bmo_count w hp.1 pb) (bmo_live w hp.2.1 pb)
  obtain ⟨v,cv⟩ := src.1 c (bmo_count w hp.1 pc) (bmo_live w hp.2.1 pc)
  exact count_add w (ih u (within_trans w ⟨e,count_one w,jl⟩ la) bu)
    (prior l c v pc la cv) (bv_power w src hp pb bc bu cv cy)

/-- The cutoff in depth can only move one way. The exponent stays fixed. -/
theorem blj_later (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (hp : CountPrime Q e o p)
    (early : BORepeat Q e o F i G) (late : BORepeat Q e o F j H)
    (ij : Within Q e o i j) (clear : BLjClear Q e o G p a) :
    BLjClear Q e o H p a := by
  obtain ⟨k,hk,ik⟩ := ij
  obtain ⟨I,more⟩ := bo_supply (F := G) hk
  have same := (bo_layers w data data late (bsp_join w early more ik) am_refl).mpr
    (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl)
  have src := (bo_layer w data early).2
  have next := blj_forward w src (bk_unit w one early) hp more clear
  intro l d x pow la dx
  have hd := bmo_count w hp.1 pow
  have nd := bmo_live w hp.2.1 pow
  obtain ⟨y,dy⟩ := (bo_layer w src more).2.1 d hd nd
  exact count_move w (next l d y pow la dy) (am_rev (same d x y hd nd dx dy))

#print axioms blj_forward
#print axioms blj_later
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
