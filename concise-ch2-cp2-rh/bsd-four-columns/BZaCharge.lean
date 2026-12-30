import BZaWeight
import BZaSpread
import BZaOrbit
import BZaFourth
import BZaQuadratic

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

/-- For a fixed leading and quadratic entry, any one linear label
    supplied by a scale contributes the original fourth power at
    its own constant label. Every other contribution is nonnegative. -/
theorem bza_at_label (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hq : rc_count Q e o q) (qp : Smaller Q e o q p) (nq : ¬ SameRow Q q o)
    (hh : rc_count Q e o h) (ht : rc_count Q e o t)
    (tp : Smaller Q e o t p) (nt : ¬ SameRow Q t o)
    (hC : Whole Q e o C') (hD : Whole Q e o D') (hE : Whole Q e o E)
    (orbit : BZaOrbit Q e o A B q h t C' D' E)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (cc : BVAt Q e o p C' c) (dd : BVAt Q e o p D' d)
    (initial : BZaTrace Q e o p e o A B a)
    (aa : am_mul Q e o a a b) (bb : am_mul Q e o b b v)
    (read : BYzSum Q e o p (BZaPower Q e o p q c d) s) :
    Within Q e o v s := by
  have tr := bza_traces w hp
  obtain ⟨u,right⟩ := tr.1 q C' D' E (.inl hq) hC hD hE
  have au := bza_orbit w hp hA hB hq qp nq hh ht tp nt orbit initial right
  obtain ⟨i,hi,ip,ei⟩ := bv_reduce w hp (count_one w)
    (fun hit => bsp_avoid_unit w e p hp hit hit) hE am_one_left
  obtain ⟨z,zi⟩ := tr.1 q c d i (.inl hq) (.inl hc) (.inl hd) (.inl hi)
  have az := am_trans au (tr.2.2 _ _ _ _ _ _ _ _ _ _ (.inl hq) hC hD hE
    (.inl hq) (.inl hc) (.inl hd) (.inl hi) (bv_equal w hp am_refl) cc dd ei right zi)
  have zz : BZaTimes Q e o (BZaTrace Q e o p) (BZaTrace Q e o p) q c d i b :=
    ⟨z,z,zi,zi,am_move w aa az az am_refl⟩
  have atI : BZaPower Q e o p q c d i v := ⟨b,b,zz,zz,bb⟩
  exact (bza_at w hi ip
    (fun _ _ hx => bza_power_count w hp (.inl hq) (.inl hc) (.inl hd) (.inl hx)) atI
    (bza_last w hp (bza_power w hp) (.inl hq) (.inl hc) (.inl hd)) read).2

theorem bza_four_equal (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (first : BZaFourth Q e o p j a t x) (last : BZaFourth Q e o p j a t y) :
    BVAt Q e o p x y := by
  obtain ⟨_,_,_,_,tt,nn,ak,jr,bx⟩ := first
  obtain ⟨_,_,_,_,tt',nn',ak',jr',cy⟩ := last
  have eq := am_congr w tt tt' am_refl am_refl
  have rr := am_congr w ak ak' am_refl (am_congr w nn nn' eq eq)
  have bc := (an_group w).single ((ag_rows w am_refl rr am_refl).mp jr) jr'
  exact byz_sq_chain w hp (byz_sq_rev w hp bx) (bcv_at_move w cy (am_rev bc) am_refl)

#print axioms bza_at_label
#print axioms bza_four_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
