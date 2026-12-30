import BYjTogether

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

/-- Test the remaining spacing contribution after clearing by n². -/
def BYjSmall (Q : X → X → Prop) (e o : X) (G F : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n s v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      am_mul Q e o n n s →
      BOScan Q e o (BLAt Q e o G (BYjRest Q e o s F) n) o n v → BEBox Q e o m s n v

theorem byj_small (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (joint : BYjTogether Q e o G)
    (coeff : BOData Q e o F) (weight : BYjWeight Q e o F) :
    BOThin Q e o (BODiv Q e o G) ↔ BYjSmall Q e o G F := by
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro thin m hm nm
    obtain ⟨j,mm⟩ := plus m m
    have hj := count_add w hm hm mm
    have nj := (ro_rise w (roc_nonnegative w hm) ⟨roc_nonnegative w hm,nm⟩ mm).2
    obtain ⟨a,ha,ok⟩ := thin j hj nj
    obtain ⟨b,hb,both⟩ := joint m j hm mm
    obtain ⟨c,hc,late⟩ := bb_middle_after w ha hb
    refine ⟨c,hc,?_⟩
    intro n s v hn nz cn nn rest
    obtain ⟨an',bn,_⟩ := late n cn
    obtain ⟨x,total⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w data)) (rc_null am_refl) hn
    obtain ⟨y,jx,_⟩ := am_total w (cd_axis w hj) x
    obtain ⟨_,_,_,_,_,_,_,_,_,forward,_⟩ := both n s F x v hn nz bn nn coeff weight total rest
    exact forward ⟨y,s,s,jx,nn,am_one_left,ok n x y s hn nz an' total jx nn⟩
  intro small m hm nm
  obtain ⟨j,mm⟩ := plus m m
  have hj := count_add w hm hm mm
  have nj := (ro_rise w (roc_nonnegative w hm) ⟨roc_nonnegative w hm,nm⟩ mm).2
  obtain ⟨a,ha,ok⟩ := small j hj nj
  obtain ⟨b,hb,both⟩ := joint m j hm mm
  obtain ⟨c,hc,late⟩ := bb_middle_after w ha hb
  refine ⟨c,hc,?_⟩
  intro n x y s hn nz cn total mx nn
  obtain ⟨an',bn,_⟩ := late n cn
  obtain ⟨v,rest⟩ := bo_exists w
    (bl_at_data w data (byj_rest w coeff (count_mul w hn hn nn)) hn) (rc_null am_refl) hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,back⟩ := both n s F x v hn nz bn nn coeff weight total rest
  exact be_read w (back (ok n s v hn nz an' nn rest)) mx nn am_one_left

#print axioms BYjSmall
#print axioms byj_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
