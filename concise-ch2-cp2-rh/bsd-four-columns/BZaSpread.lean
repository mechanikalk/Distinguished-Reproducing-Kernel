import BZaFactor
import BZaSingle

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

def BZaPower (Q : X → X → Prop) (e o p : X) : X → X → X → X → X → Prop :=
  BZaTimes Q e o (BZaTimes Q e o (BZaTrace Q e o p) (BZaTrace Q e o p))
    (BZaTimes Q e o (BZaTrace Q e o p) (BZaTrace Q e o p))

theorem bza_power (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) : BZaRows Q e o p (BZaPower Q e o p) := by
  have sq := bza_times w (bza_traces w hp) (bza_traces w hp)
  exact bza_times w sq sq

theorem bza_power_count (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c) (hd : Whole Q e o d)
    (read : BZaPower Q e o p a b c d s) : rc_count Q e o s := by
  have data := bza_traces w hp
  have sq := bza_times w data data
  have eq := fun {F₄ : X → X → X → X → X → Prop} (law : BZaRows Q e o p F₄) =>
    fun x y => law.2.2 a b c d a b c d x y ha hb hc hd ha hb hc hd
      (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp am_refl)
  obtain ⟨u,v,left,right,uv⟩ := read
  exact whole_square w (sq.2.1 _ _ _ _ _ ha hb hc hd left)
    (am_move w uv am_refl (eq sq v u right left) am_refl)

theorem bza_use (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (law : BZaFactor Q e o p F₅ G₄) (read : BZaSum Q e o p G₄ s) :
    BYzSum Q e o p (fun i => BZaSum Q e o p (fun a b c d => F₅ a b c d i)) s :=
  bza_expand w hp law.1 law.2.1 law.2.2 read

/-- Read the same fourth power sum by the four abscissas instead.
    In particular, coincident abscissas keep their full multiplicity. -/
theorem bza_spread (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (read : BZaSum Q e o p (BZaPower Q e o p) s) :
    BZaSum Q e o p (fun x y z i => BZaSum Q e o p (BZaFour Q e o p x y z i)) s := by
  have source := bza_original w hp
  have tr := bza_traces w hp
  have sq := bza_times w tr tr
  have xs := bza_use w hp (bza_right w hp (bza_right w hp source tr) sq) read
  refine bza_transfer w ?_ xs am_refl
  intro x u hx xu
  have fx := bza_value w hp hx
  have ys := bza_use w hp (bza_right w hp (bza_left w hp fx source) sq) xu
  refine bza_transfer w ?_ ys am_refl
  intro y v hy yv
  have xy := bza_times w fx (bza_value w hp hy)
  have zs := bza_use w hp (bza_left w hp xy (bza_right w hp source tr)) yv
  refine bza_transfer w ?_ zs am_refl
  intro z a hz za
  exact bza_use w hp (bza_left w hp xy (bza_left w hp (bza_value w hp hz) source)) za

#print axioms BZaPower
#print axioms bza_power
#print axioms bza_power_count
#print axioms bza_use
#print axioms bza_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
