import BZdLoss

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

/-- Among the lost multiples of p take exactly those missed by p².
    Their cofactor runs over the old support v, at the original depth. -/
theorem bzd_once (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (fresh : ¬ CountDvd Q e o p v)
    (pv : am_mul Q e o p v u) (pp : am_mul Q e o p p b) (pa : G p a)
    (stride : BKAt Q e o (BFsKeep Q o (BFsInside Q e o v) G) n p y)
    (once : BOTotal Q e o (BFsKeep Q o (fun i => ¬ CountDvd Q e o b i)
        (BFsKeep Q o (CountDvd Q e o p) (BFsKeep Q o (BFsInside Q e o u) G))) n z) :
    am_mul Q e o a y z := by
  have hu := count_mul w hp.1 hv pv
  have src := bfs_keep w data (bfs_inside w hu)
  have multiples := bfs_keep w src (bic_test w hp.1)
  have out := bfs_keep w multiples (bfs_neg (bic_test w (count_mul w hp.1 hp.1 pp)))
  have stable := bfs_stable w hp hu ⟨v,hv,pv⟩
  have axis := am_star_axis w (whole_real w (data.2.1 p a hp.1 hp.2.1 pa))
  refine bsim_prefix (F := BOScan Q e o (BKStride Q e o
    (BFsKeep Q o (BFsInside Q e o v) G) p) o) w (bo_sum_data w out) axis ?_ stride once
  intro i r s _ _ _ left right
  refine bsim_prefix w out axis ?_ left right
  rintro q x c _ nq _ (⟨j,hj,pj,read⟩|⟨miss,xo⟩) obs
  · have nj := fun jo => nq ((am_zero w pj).mpr (.inr jo))
    have equiv := bfs_inside_more w hp hv pv j
    have see := stable j q hj nj pj
    have pq : CountDvd Q e o p q := ⟨j,hj,pj⟩
    rcases read with ⟨yes,jx⟩|⟨no,xo⟩
    · have skip := fun hit => fresh ((equiv.mp yes).2 hit)
      have miss := fun bq => skip (bhc_unscale w hp.2.1 hp.1 pp pj bq)
      have val := (obs.resolve_right (fun bad => bad.1 miss)).2
      have keep := (val.resolve_right (fun bad => bad.1 pq)).2
      have qc := (keep.resolve_right (fun bad => bad.1 (see.mp (equiv.mp yes).1))).2
      exact fac p e p j q a x c hp (rpow_one w (cd_axis w hp.1)) hj skip pj pa jx qc
    have co : SameRow Q c o := by
      rcases obs with ⟨miss,val⟩|zero
      · have keep := (val.resolve_right (fun bad => bad.1 pq)).2
        refine (keep.resolve_left (fun hit => no (equiv.mpr ⟨see.mpr hit.1,?_⟩))).2
        rintro ⟨d,hd,pd⟩
        exact (miss ⟨d,hd,am_compose w pp pd pj⟩).elim
      exact zero.2
    exact am_move w (am_zero_right w axis) am_refl (am_rev xo) (am_rev co)
  have co : SameRow Q c o := by
    rcases obs with ⟨_,val⟩|zero
    · exact (val.resolve_left (fun hit => miss hit.1)).2
    exact zero.2
  exact am_move w (am_zero_right w axis) am_refl (am_rev xo) (am_rev co)

#print axioms bzd_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
