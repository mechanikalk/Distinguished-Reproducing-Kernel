import BYzColumn
import BYzSwap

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The sum over abscissas is determined before comparing different
    translations of the cubic. -/
theorem byz_curve (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) :
    BYzData Q e o (fun B c => BYzSum Q e o p (BYzCol Q e o A p B) c) :=
  byz_sums (R':=BYzCol Q e o A p) w (fun _ hB => byz_col w hp hA (.inl hB))
    (fun _ hx => byz_vary w hp hA hx) hp.1

/-- The signed row completes the actual affine column count to p.
    The extra unit has already been accounted for in the grid. -/
def BYzTrace (Q : X → X → Prop) (e o A p B s : X) : Prop :=
  ∃ c, BYzSum Q e o p (BYzCol Q e o A p B) c ∧ IntrinsicSum Q c s p

theorem byz_trace (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) :
    BYzData Q e o (BYzTrace Q e o A p) := by
  have curve := byz_curve w hp hA
  have grp := an_group w
  refine ⟨?_,?_,?_⟩
  · intro B hB
    obtain ⟨c,scan⟩ := curve.1 B hB
    obtain ⟨s,cs⟩ := grp.reversible.onto c p
    exact ⟨s,c,scan,cs⟩
  · rintro B _ hB ⟨c,scan,cs⟩
    exact bpo_diff w (.inl hp.1) (curve.2.1 B c hB scan) (an_swap w cs)
  rintro B D' _ _ hB bd ⟨c,read,cs⟩ ⟨d,other,dt⟩
  have cd := curve.2.2 B D' c d hB bd read other
  exact grp.cancel ((ag_rows w cd am_refl am_refl).mp cs) dt am_refl

/-- At every retained prime this signed row agrees with the original
    coefficient, including for a negative constant term. -/
theorem byz_prime (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (keep : ¬ CountDvd Q e o p h)
    (obs : BUCoeff Q e o A B h p a) :
    BYzTrace Q e o A p B a := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨_,m,c,j,sq,scan,ca⟩ := bcv_trace w hA hB hh hp keep obs
  obtain ⟨N,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  obtain ⟨d,cols,de⟩ := byz_columns w hp hA hB
    (show BUCount Q e o A B p N from ⟨m,c,j,sq,scan,ce⟩)
  exact ⟨d,cols,(ag_rows w (rc_injective w ce de am_refl) am_refl am_refl).mp ca⟩

#print axioms byz_curve
#print axioms BYzTrace
#print axioms byz_trace
#print axioms byz_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
