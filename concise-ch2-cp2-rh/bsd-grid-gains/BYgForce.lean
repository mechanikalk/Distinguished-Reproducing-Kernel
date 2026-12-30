import BYgUse
import BYgLimit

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

variable {E₀ : Prop}

/-- Iterate the unit gain through c and once more. No maximal recoverable
    list or decision procedure for closure is used. -/
theorem byg_force (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c)
    (cap : ∀ n, BYgPack Q e o r H C n → Within Q e o n c)
    (gain : BYgGain Q e o r c e H C H')
    (base : ∀ u v, H' u → BCeIn Q e o r u v → H u v → BZkRead Q e o r C H u ∨ E₀) :
    E₀ := by
  have grow : ∀ n d, rc_count Q e o n → IntrinsicSum Q n e d →
      BYgPack Q e o r H C n ∨ E₀ → BYgPack Q e o r H C d ∨ E₀ := by
    rintro n d hn nd (old|done)
    · exact byg_pull base (gain n d hn (cap n old) nd old)
    exact .inr done
  have all := rc_induct hc (fun n => BYgPack Q e o r H C n ∨ E₀)
    (fun _ no => .inl ⟨fun _ _ => False,fun _ first _ => first _ no,fun _ _ bad => bad.elim⟩)
    (fun n d hn ih nd => grow n d hn nd ih)
  obtain ⟨d,cd⟩ := (an_group w).reversible.toProbeSum.total c e
  exact (grow c d hc cd all).resolve_left (fun pack =>
    read_no_back w ⟨e,count_one w,am_one_live w,cd⟩ (cap d pack))

/-- For the gain from C+z to C+y only the old C seeds are shared.
    Recovering y on the lower side would collapse the count gap. -/
theorem byg_needed (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c)
    (cap : ∀ n, BYgPack Q e o r H H' n → Within Q e o n c)
    (sub : ∀ u, C u → H' u)
    (gain : BYgGain Q e o r c e H H' (fun a => C a ∨ SameRow Q x a)) :
    BZkRead Q e o r (fun a => C a ∨ SameRow Q x a) H x ∧ ¬ BZkRead Q e o r H' H x := by
  constructor
  · refine byg_force w hc cap gain ?_
    rintro u v (seed|xu) pair hit
    · exact .inl (fun _ first _ _ => first u v (sub u seed) pair hit)
    exact .inr (fun _ first move _ => move u x (first u v (.inr xu) pair hit) (am_rev xu))
  intro back
  refine byg_force w hc cap gain ?_
  rintro u v (seed|xu) pair hit
  · exact .inl (fun _ first _ _ => first u v (sub u seed) pair hit)
  exact .inl (fun S first move line => move x u (back S first move line) xu)

#print axioms byg_force
#print axioms byg_needed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
