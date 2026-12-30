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

/-- If the divisor pass grows by i+1 on successive powers, its increments
    are nonnegative and grow by i on that very same prefix. -/
theorem blj_strip_step (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (one : F e e) (hp : CountPrime Q e o p) (hi : rc_count Q e o i)
    (ij : IntrinsicSum Q i e j) (grow : BLjGrow Q e o (BODiv Q e o F) p j a) :
    BLjGrow Q e o F p i a := by
  have out := bo_repeat_data w data
  have unit : BODiv Q e o F e e := bo_initial w (cd_self w (count_one w)) one
  have gain : ∀ k l d b x y u, rpow_at Q e o p k d → IntrinsicSum Q k e l →
      Within Q e o l a → am_mul Q e o p d b → BODiv Q e o F d x →
      F b y → am_mul Q e o i x u → Within Q e o u y := by
    intro k l d b x y u pow kl la db dx by' ix
    have ka := within_trans w ⟨e,count_one w,kl⟩ la
    obtain ⟨hx,next⟩ := grow k d x pow ka dx
    obtain ⟨v,bv⟩ := out.1 b (count_mul w hp.1 (bmo_count w hp.1 pow) db)
      (aq_live w db hp.2.1 (bmo_live w hp.2.1 pow))
    obtain ⟨t,_,jx⟩ := cd_mul w (rc_succ hi ij) hx
    exact be_skip w (ad_right w (an_group w) ij ix am_one_left jx)
      (an_swap w (bv_power w data hp pow db dx by' bv)) (next l b v t kl la db bv jx)
  intro k d x pow ka dx
  obtain ⟨z,dz⟩ := out.1 d (bmo_count w hp.1 pow) (bmo_live w hp.2.1 pow)
  have lower : rc_count Q e o x ∧ Within Q e o x z := by
    rcases rpow_cases pow with ⟨_,de⟩|⟨m,c,prev,mk,cd⟩
    · have ex := data.2.2 e d e x (count_one w) (am_one_live w) (am_rev de) one dx
      have ez := out.2.2 e d e z (count_one w) (am_one_live w) (am_rev de) unit dz
      exact ⟨count_move w (count_one w) ex,o,rc_null am_refl,
        (rc_add_zero w am_refl).mpr (am_trans (am_rev ex) ez)⟩
    obtain ⟨v,cv⟩ := out.1 c (bmo_count w hp.1 prev) (bmo_live w hp.2.1 prev)
    have ma := within_trans w ⟨e,count_one w,mk⟩ ka
    have hv := (grow m c v prev ma cv).1
    obtain ⟨r,hr,iv⟩ := cd_mul w hi hv
    obtain ⟨s,hs,rs⟩ := gain m k c d v x r prev mk ka cd cv dx iv
    exact ⟨count_add w hr hs rs,v,hv,an_swap w (bv_power w data hp prev cd cv dx dz)⟩
  refine ⟨lower.1,?_⟩
  intro l b y u kl la db by' ix
  obtain ⟨r,_,iz⟩ := cd_mul w hi (grow k d z pow ka dz).1
  exact within_trans w (be_mono w hi lower.2 ix iz) (gain k l d b z y r pow kl la db dz by' iz)

/-- Strip every divisor pass without shortening the prefix of powers. -/
theorem blj_strip (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (one : F e e) (hp : CountPrime Q e o p) (path : BORepeat Q e o F i G)
    (grow : BLjGrow Q e o G p i a) :
    ∀ k d x, rpow_at Q e o p k d → Within Q e o k a → F d x → rc_count Q e o x := by
  refine (path (fun j H => BORepeat Q e o F j H ∧
    (BLjGrow Q e o H p j a → BLjClear Q e o F p a)) ?_ ?_).2 grow
  · exact fun _ jo => ⟨bo_begin jo,fun start k d x pow ka dx => (start k d x pow ka dx).1⟩
  rintro j l H ⟨earlier,ih⟩ jl
  obtain ⟨hj,src⟩ := bo_layer w data earlier
  exact ⟨bo_more earlier jl,fun step =>
    ih (blj_strip_step w src (bk_unit w one earlier) hp hj jl step)⟩

#print axioms blj_strip_step
#print axioms blj_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
