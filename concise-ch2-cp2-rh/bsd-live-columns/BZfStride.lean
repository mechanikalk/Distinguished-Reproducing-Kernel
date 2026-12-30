import BZeModel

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

/-- Repeat the same p-spacing, retaining every signed term at the given
    endpoint. Depth zero observes exactly the starting row. -/
def BZfStride (Q : X → X → Prop) (e o p : X) (F : X → X → Prop)
    (n : X) (G : X → X → Prop) : Prop :=
  ∀ C : X → (X → X → Prop) → Prop,
    (∀ a, SameRow Q a o → C a F) →
    (∀ a b H, C a H → IntrinsicSum Q a e b → C b (BKStride Q e o H p)) → C n G

theorem bzf_begin (no : SameRow Q n o) : BZfStride Q e o p F n F :=
  fun _ start _ => start n no

theorem bzf_more (path : BZfStride Q e o p F a G) (ab : IntrinsicSum Q a e b) :
    BZfStride Q e o p F b (BKStride Q e o G p) :=
  fun C start step => step a b G (path C start step) ab

theorem bzf_supply (hn : rc_count Q e o n) : ∃ G, BZfStride Q e o p F n G := by
  refine rc_induct hn (fun x => ∃ H, BZfStride Q e o p F x H)
    (fun _ xo => ⟨F,bzf_begin xo⟩) ?_
  rintro a b _ ⟨H,h⟩ ab
  exact ⟨_,bzf_more h ab⟩

theorem bzf_layer (w : rw_marked Q e o f M D P) (src : BOData Q e o F) (hp : CountPrime Q e o p)
    (path : BZfStride Q e o p F n G) : rc_count Q e o n ∧ BOData Q e o G := by
  refine path (fun x H => rc_count Q e o x ∧ BOData Q e o H)
    (fun _ xo => ⟨rc_null xo,src⟩) ?_
  exact fun _ _ _ old ab => ⟨rc_succ old.1 ab,bk_stride w old.2 hp.1 hp.2.1⟩

theorem bzf_last (path : BZfStride Q e o p F n G) (C : X → (X → X → Prop) → Prop)
    (start : ∀ a, SameRow Q a o → C a F)
    (step : ∀ a b H, BZfStride Q e o p F a H → IntrinsicSum Q a e b → C b (BKStride Q e o H p)) :
    C n G := by
  refine (path (fun x H => BZfStride Q e o p F x H ∧ C x H)
    (fun _ xo => ⟨bzf_begin xo,start _ xo⟩) ?_).2
  exact fun a b H old ab => ⟨bzf_more old.1 ab,step a b H old.1 ab⟩


theorem bzf_same (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : CountPrime Q e o p) (left : BZfStride Q e o p F i G)
    (right : BZfStride Q e o p F j H) (eq : SameRow Q i j) : BOAgree Q e o G H := by
  refine (left (fun x R => rc_count Q e o x ∧
    ∀ y S, BZfStride Q e o p F y S → SameRow Q x y → BOAgree Q e o R S) ?_ ?_).2 j H right eq
  · intro x xo
    refine ⟨rc_null xo,?_⟩
    intro y S r
    refine bzf_last r (fun b T => SameRow Q x b → BOAgree Q e o F T) ?_ ?_
    · exact fun _ _ _ n a b hn nn => data.2.2 n n a b hn nn am_refl
    intro a b T path ab xb
    exact (roc_live w (bzf_layer w data hp path).1 ab (am_trans (am_rev xb) xo)).elim
  rintro a b R ⟨ha,ih⟩ ab
  refine ⟨rc_succ ha ab,?_⟩
  intro y S r
  refine bzf_last r (fun z T => SameRow Q b z → BOAgree Q e o (BKStride Q e o R p) T)
    (fun _ zo bz => (roc_live w ha ab (am_trans bz zo)).elim) ?_
  intro x z T path xz bz
  exact be_scan_outer w (bzf_layer w data hp path).2 hp.1 hp.2.1
    (ih x T path (rc_injective w ab xz bz))

#print axioms BZfStride
#print axioms bzf_begin
#print axioms bzf_more
#print axioms bzf_supply
#print axioms bzf_layer
#print axioms bzf_last
#print axioms bzf_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
