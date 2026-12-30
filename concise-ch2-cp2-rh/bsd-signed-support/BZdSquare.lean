import BZdOnce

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

/-- The square part is read on the original extended support u.
    The first-power stride uses only the common base v. -/
def BZdSquare (Q : X → X → Prop) (e o n p v u a z : X) (G : X → X → Prop) : Prop :=
  ∃ b y s h, am_mul Q e o p p b ∧
    BKAt Q e o (BFsKeep Q o (BFsInside Q e o v) G) n p y ∧
    am_mul Q e o a y s ∧
    BOTotal Q e o (BFsKeep Q o (CountDvd Q e o b) (BFsKeep Q o (BFsInside Q e o u) G)) n h ∧
    IntrinsicSum Q s h z ∧ (Smaller Q e o n b → SameRow Q h o) ∧
    ∀ k, rc_count Q e o k → Smaller Q e o k p → IntrinsicSum Q p k n →
      IntrinsicSum Q k e y

theorem bzd_square (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hn : rc_count Q e o n) (hp : CountPrime Q e o p) (hv : rc_count Q e o v)
    (fresh : ¬ CountDvd Q e o p v) (pv : am_mul Q e o p v u) (pa : G p a)
    (lost : BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p) (BFsKeep Q o (BFsInside Q e o u) G)) n z) :
    BZdSquare Q e o n p v u a z G := by
  have hu := count_mul w hp.1 hv pv
  obtain ⟨b,hb,pp⟩ := cd_mul w hp.1 hp.1
  have base := bfs_keep w data (bfs_inside w hv)
  obtain ⟨y,stride⟩ := (bk_at_data w base hn).1 p hp.1 hp.2.1
  have src := bfs_keep w data (bfs_inside w hu)
  have multiples := bfs_keep w src (bic_test w hp.1)
  have ok := bic_test w hb
  have left := bfs_keep w multiples ok
  have right := bfs_keep w multiples (bfs_neg ok)
  obtain ⟨h,twice⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  obtain ⟨s,once⟩ := bo_exists w (bo_sum_data w right) (rc_null am_refl) hn
  have hs := (bfs_totals w left right multiples (bfs_add w multiples ok)).1 n h s z twice once lost
  have square : BOTotal Q e o (BFsKeep Q o (CountDvd Q e o b) (BFsKeep Q o (BFsInside Q e o u) G)) n h := by
    refine bsx_scan ?_ twice
    intro _ _ read
    refine bsx_scan ?_ read
    rintro _ _ (⟨bd,val⟩|no)
    · have pd := cd_trans w (show CountDvd Q e o p b from ⟨p,hp.1,pp⟩) bd
      exact .inl ⟨bd,(val.resolve_right (fun bad => bad.1 pd)).2⟩
    exact .inr no
  refine ⟨b,y,s,h,pp,stride,bzd_once w data fac hp hv fresh pv pp pa stride once,
    square,an_swap w hs,?_,?_⟩
  · intro nb
    refine blong_empty_prefix w square (bo_inside w) ?_
    intro i x _ _ inn scan
    refine blong_empty_prefix w scan inn ?_
    intro d v _ nd dn obs
    exact (obs.resolve_left (fun hit => read_no_back w nb
      (within_trans w (divisor_within w hb nd hit.1) dn))).2
  intro k hk kp pk
  have unit : BFsInside Q e o v e := fun q hq qe => (bsp_avoid_unit w e q hq qe qe).elim
  exact bk_single w base (.inl ⟨unit,one⟩) hp.1 hp.2.1 hk kp pk stride

#print axioms BZdSquare
#print axioms bzd_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
