import BYaSelect
import BYaShift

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

/-- If each retained prime whose predecessor misses v is blank,
    a product containing every retained blank prime through n forces every
    surviving index to have unit residue. -/
theorem bya_cover (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (ht : rc_count Q e o t)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (blank : ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      rc_count Q e o a → IntrinsicSum Q a e p → ¬ CountDvd Q e o v a →
      ∀ y, F p y → SameRow Q y o)
    (hn : rc_count Q e o n) :
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ BSpAvoid Q e o t s ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p s → ∀ y, F p y → SameRow Q y o) ∧
      ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
        BSpAvoid Q e o t i → BSpAvoid Q e o s i → CongruentCount Q e o v i e := by
  obtain ⟨m,hm,nm,cover⟩ := count_common_multiple w hn
  obtain ⟨s,hs,ns,avoid,zeros,all⟩ := bya_select w data ht hm nm
  refine ⟨s,hs,ns,avoid,zeros,?_⟩
  intro i hi ni lim ti si
  refine (bcl_axis_factor w hv nv hi ni).resolve_right ?_
  rintro ⟨p,a,hp,pi',ha,ap,miss⟩
  have pt := ti p hp pi'
  exact si p hp pi' (all p hp (cd_trans w pi' (cover i hi ni lim)) pt
    (blank p a hp pt ha ap miss))

#print axioms bya_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
