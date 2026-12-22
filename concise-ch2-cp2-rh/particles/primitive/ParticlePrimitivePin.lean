import ParticlePrimitivePhase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Fixing the image of one unit fixes a whole reversing correspondence
    up to row names. The two independent probes are the unit itself
    and its partner. -/
theorem particle_reverse_pin (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L S') (hits : ∀ x y, S' x y → K x y e ∧ L x y e)
    (uu : ap_value Q e o u u e) (first : R' u v) (second : S' u v) :
    ∀ x y z, R' x y → S' x z → SameRow Q y z := by
  have basis := particle_reverse_frame w kc lp rev cells uu first
  intro x y z xy xz
  obtain ⟨a,xu,_⟩ := ap_total w x u
  obtain ⟨b,xv,_⟩ := ap_total w x v
  obtain ⟨c,uy,_⟩ := ap_total w u y
  obtain ⟨d,uz,_⟩ := ap_total w u z
  have bc := particle_reverse_skew w kc lp rev cells x u y v b c xy first xv uy
  have bd := particle_reverse_skew w kc lp other hits x u z v b d xz second xv uz
  have cd := an_unique w bc bd
  have vy := ((particle_reverse_pair w kc lp rev.1).mp rev xy first a).mp xu
  have vz := ((particle_reverse_pair w kc lp other.1).mp other xz second a).mp xu
  obtain ⟨p,_,cp,_⟩ := am_star_total w uy.1
  obtain ⟨q,_,aq,_⟩ := am_star_total w vy.1
  exact frame_separates w basis (ap_swap w uy cp) (ap_swap w uz (am_star_move w cp cd am_refl))
    (ap_swap w vy aq) (ap_swap w vz aq)

/-- There is exactly one relative scalar across the whole carrier.
    It has unit norm, and every such scalar can be used. -/
theorem particle_reverse_global (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L S') (hits : ∀ x y, S' x y → K x y e ∧ L x y e) :
    ∃ a, NormAt Q e o a e ∧
      (∀ x y z, R' x y → S' x z → am_mul Q e o a y z) ∧
      ∀ b, (∀ x y z, R' x y → S' x z → am_mul Q e o b y z) → SameRow Q b a := by
  have ee : ap_value Q e o e e e := ap_scalar w am_unit
  obtain ⟨u,eu⟩ := rev.1 e
  obtain ⟨v,ev⟩ := other.1 e
  have p := particle_reverse_frame w kc lp rev cells ee eu
  have q := particle_reverse_frame w kc lp other hits ee ev
  obtain ⟨a,unit,au⟩ := frame_phase w p q
  obtain ⟨T,third,tests,graph⟩ := particle_reverse_phase w kc lp rev cells unit
  have pin := particle_reverse_pin w kc lp third tests other hits ee ((graph _ _).mpr ⟨u,eu,au⟩) ev
  refine ⟨a,unit,?_,?_⟩
  · intro x y z xy xz
    obtain ⟨b,ay,_⟩ := am_total w (ad_axis w au) y
    have bz := pin _ _ _ ((graph _ _).mpr ⟨y,xy,ay⟩) xz
    exact am_move w ay am_refl am_refl bz
  intro b all
  have nu := fun h => am_one_live w ((ah_anisotropic w p.2.2.1).mpr h)
  exact particle_action_cancel w nu (all e u v eu ev) au

#print axioms particle_reverse_pin
#print axioms particle_reverse_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
