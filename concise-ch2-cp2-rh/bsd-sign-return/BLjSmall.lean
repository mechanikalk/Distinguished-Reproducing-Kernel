import BLjSmallStep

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

/-- Growth through a finite prefix requires only one further sign. -/
theorem blj_small (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p g) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hJ : rc_count Q e o J) (ij : Within Q e o i J)
    (jj : IntrinsicSum Q J J l)
    (lg : am_mul Q e o l g u) (up : Within Q e o u p)
    (ii : am_mul Q e o J J q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p)
    (αβ : IntrinsicSum Q α e β) (pos : BLjClear Q e o G p β) :
    BLjGrow Q e o G p J α := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have ab : Within Q e o α β := ⟨e,count_one w,αβ⟩
  intro k a x pa ka ax
  have main : ∀ x, Within Q e o k α → G a x →
      ∃ b z, rpow_at Q e o r k b ∧ G b z ∧ Within Q e o z x := by
    refine rpow_induct pa (fun k a => ∀ x, Within Q e o k α → G a x →
      ∃ b z, rpow_at Q e o r k b ∧ G b z ∧ Within Q e o z x) ?_ ?_
    · intro k a ko ae x _ ax
      have ex := data.2.2 e a e x (count_one w) (am_one_live w) (am_rev ae) one ax
      exact ⟨e,e,(rpow_zero_iff w (cd_axis w hr.1) ko).mpr am_refl,one,
        o,rc_null am_refl,(rc_add_zero w am_refl).mpr ex⟩
    intro k j a m pa prior kj am v ja mv
    obtain ⟨x,ax⟩ := data.1 a (bmo_count w hp.1 pa) (bmo_live w hp.2.1 pa)
    have ka := within_trans w ⟨e,count_one w,kj⟩ ja
    have hx := pos _ _ _ pa (within_trans w ka ab) ax
    have hv := pos _ _ _ (rpow_succ pa kj am) (within_trans w ja ab) mv
    exact (blj_small_step w hA hB mask hp keep fp hr cut path hJ ij jj lg up ii gap
      pa kj am ax mv hx hv (prior x ka ax)
      (fun _ _ _ jt pc => pos _ _ _ pc (bds_harmonic_add w ja (bo_inside w) jt αβ))).1
  have hx := pos _ _ _ pa (within_trans w ka ab) ax
  refine ⟨hx,?_⟩
  intro j m v u kj ja am mv jx
  have hv := pos _ _ _ (rpow_succ pa kj am) (within_trans w ja ab) mv
  exact (blj_small_step w hA hB mask hp keep fp hr cut path hJ ij jj lg up ii gap
      pa kj am ax mv hx hv (main x ka ax)
    (fun _ _ _ jt pc => pos _ _ _ pc (bds_harmonic_add w ja (bo_inside w) jt αβ))).2 u jx

#print axioms blj_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
