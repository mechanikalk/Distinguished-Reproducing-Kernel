import BZaProduct
import BZaLine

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

/-- Comparison of a reading with its value after t copies of one
    common coefficient change. -/
def BZaFixed (Q : X → X → Prop) (e o A B C D : X) (F : X → X → X → X → X → Prop) : Prop :=
  ∀ a b c d t s u, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d → rc_count Q e o t →
    F a b c d s → BZaVia Q e o A B C D F a b c d t u → SameRow Q s u

theorem bza_join (w : rw_marked Q e o f M D P)
    (left : BZaFixed Q e o A B C' D' F₄)
    (right : BZaFixed Q e o A B C' D' G₄) :
    BZaFixed Q e o A B C' D' (BZaTimes Q e o F₄ G₄) := by
  rintro a b c d t s u ha hb hc hd ht ⟨l,r,fl,gr,lr⟩
    ⟨a₁,b₁,c₁,d₁,aa,bb,cc,dd,i,j,fi,gj,ij⟩
  exact am_congr w lr ij
    (left _ _ _ _ _ _ _ ha hb hc hd ht fl ⟨a₁,b₁,c₁,d₁,aa,bb,cc,dd,fi⟩)
    (right _ _ _ _ _ _ _ ha hb hc hd ht gr ⟨a₁,b₁,c₁,d₁,aa,bb,cc,dd,gj⟩)

theorem bza_still (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (hi : rc_count Q e o i)
    (zero : ∀ v, BZaEval Q e o A B C' D' i v → SameRow Q v o) :
    BZaFixed Q e o A B C' D' (BZaCol Q e o p i) :=
  fun _ _ _ _ _ _ _ ha hb hc hd ht => bza_fixed w hp ha hb hc hd hA hB hC hD hi ht zero

/-- A factor fixed along this direction preserves cancellation. -/
theorem bza_drop (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (l : BZaRows Q e o p F₄) (r : BZaRows Q e o p G₄)
    (still : BZaFixed Q e o A B C' D' F₄)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c) (hd : Whole Q e o d)
    (zero : ∀ s, BYzSum Q e o p (BZaVia Q e o A B C' D' G₄ a b c d) s → SameRow Q s o)
    (read : BYzSum Q e o p (BZaVia Q e o A B C' D' (BZaTimes Q e o F₄ G₄) a b c d) u) :
    SameRow Q u o := by
  obtain ⟨v,fv⟩ := l.1 _ _ _ _ ha hb hc hd
  have hv := l.2.1 _ _ _ _ _ ha hb hc hd fv
  obtain ⟨s,small⟩ := byz_exist w ((bza_via w hp hA hB hC hD r).2 _ _ _ _ ha hb hc hd) hp.1
  have large := (bza_via w hp hA hB hC hD (bza_times w l r)).2 _ _ _ _ ha hb hc hd
  have product : am_mul Q e o v s u := by
    refine byz_scale w hv large ?_ small read
    rintro t x y ht gx ⟨a₁,b₁,c₁,d₁,aa,bb,cc,dd,m,n,fm,gn,mn⟩
    have vm := still _ _ _ _ _ _ _ ha hb hc hd ht fv ⟨a₁,b₁,c₁,d₁,aa,bb,cc,dd,fm⟩
    have xn := ((bza_via w hp hA hB hC hD r).2 _ _ _ _ ha hb hc hd).2.2 t t x n ht
      am_refl gx ⟨a₁,b₁,c₁,d₁,aa,bb,cc,dd,gn⟩
    exact am_move w mn (am_rev vm) (am_rev xn) am_refl
  exact (am_zero w product).mpr (.inr (zero s small))

#print axioms BZaFixed
#print axioms bza_join
#print axioms bza_still
#print axioms bza_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
