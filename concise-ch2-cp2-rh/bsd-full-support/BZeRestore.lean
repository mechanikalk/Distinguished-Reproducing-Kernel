import BZdModel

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

/-- A cost is fixed at p before the support, the other costs and
    the endpoint. The same proof covers arbitrary powers of p. -/
def BZeRestore (Q : X → X → Prop) (e o j s p : X) (G : X → X → Prop) : Prop :=
  ∃ l, rc_count Q e o l ∧ ∀ t, rc_count Q e o t → CountDvd Q e o p t →
    ∀ c d, rc_count Q e o c → am_mul Q e o l c d →
      BZcBand Q e o j s c (BFsKeep Q o (BFsInside Q e o t) (BSpCut Q e o p G)) →
      BZcBand Q e o j s d (BFsKeep Q o (BFsInside Q e o t) G)

/-- Erasing every copy of p from t gives the literal cut on its row.
    If t already avoids v, the smaller support avoids p*v. -/
theorem bze_strip (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (hv : rc_count Q e o v) (pv : am_mul Q e o p v r)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (old : BSpAvoid Q e o v t) :
    ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o a t ∧ BSpAvoid Q e o r a ∧
      BOAgree Q e o (BFsKeep Q o (BFsInside Q e o t) (BSpCut Q e o p G))
        (BFsKeep Q o (BFsInside Q e o a) G) := by
  obtain ⟨a,ha,na,small,which⟩ := bzc_strip w hp.1 ht nt
  have fresh : ¬ CountDvd Q e o p a := fun hit => ((which p hp).mp hit).2 (cd_self w hp.1)
  have clean : BSpAvoid Q e o r a := (bsp_avoid_more w hp hv pv a).mpr
    ⟨fun q hq qa => old q hq ((which q hq).mp qa).1,fresh⟩
  refine ⟨a,ha,na,small,clean,?_⟩
  intro n x y hn nn left right
  rcases right with ⟨inside,read⟩|⟨outside,yo⟩
  · have keep : BFsInside Q e o t n := fun q hq qn => ((which q hq).mp (inside q hq qn)).1
    have cut := (left.resolve_right (fun bad => bad.1 keep)).2
    have nx := (cut.resolve_left (fun bad => fresh (inside p hp bad.1))).2
    exact data.2.2 n n x y hn nn am_refl nx read
  refine am_trans ?_ (am_rev yo)
  rcases left with ⟨yes,⟨_,xo⟩|⟨miss,_⟩⟩|⟨_,xo⟩
  · exact xo
  · exact (outside (fun q hq qn => (which q hq).mpr ⟨yes q hq qn,
      fun qp => miss (cd_move w qn (bhc_prime w hq hp qp) am_refl)⟩)).elim
  exact xo

/-- The coefficient of the first-sum estimate has d-th power at
    most K times the support multiplier. K precedes the choice of t. -/
def BZeCost (Q : X → X → Prop) (e o j s d b r : X) (G : X → X → Prop) : Prop :=
  ∀ t, rc_count Q e o t → ¬ SameRow Q t o → BSpAvoid Q e o r t →
    ∃ c z a, rc_count Q e o c ∧ rpow_at Q e o c d z ∧
      am_mul Q e o b t a ∧ Within Q e o z a ∧
      BZcBand Q e o j s c (BFsKeep Q o (BFsInside Q e o t) G)

#print axioms BZeRestore
#print axioms bze_strip
#print axioms BZeCost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
