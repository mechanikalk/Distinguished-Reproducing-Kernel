import BZaSingle
import BZaPairsBase
import BZaExpand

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

variable {F₄ G₄ : X → X → X → X → X → Prop}

/-- A pointwise inclusion of the readings preserves their total
    on all four scans, with no change of the coefficient labels. -/
theorem bza_unpaired_transfer (w : rw_marked Q e o f M D P)
    (law : ∀ a b c d t, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      F₄ a b c d t → G₄ a b c d t)
    (read : BZaSum Q e o p F₄ s) : BZaSum Q e o p G₄ s := by
  let fold := BZaFold Q e o p
  refine bza_transfer (F:=fold (fold (fold F₄)) o o o) (G:=fold (fold (fold G₄)) o o o)
    w ?_ read am_refl
  intro a _ ha first
  refine bza_transfer (F:=fold (fold F₄) o o a) (G:=fold (fold G₄) o o a) w ?_ first am_refl
  intro b _ hb second
  refine bza_transfer (F:=fold F₄ o a b) (G:=fold G₄ o a b) w ?_ second am_refl
  intro c _ hc third
  refine bza_transfer (F:=F₄ a b c) (G:=G₄ a b c) w ?_ third am_refl
  exact fun d t hd => law a b c d t (.inl ha) (.inl hb) (.inl hc) (.inl hd)

/-- Exchange the last two factors without changing their product. -/
theorem bza_unpaired_flip (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hi : rc_count Q e o i)
    (read : BZaSum Q e o p (BZaFour Q e o p x y z i) s) :
    BZaSum Q e o p (BZaFour Q e o p x y i z) s := by
  refine bza_unpaired_transfer w ?_ read
  rintro a b c d t ha hb hc hd ⟨u,v,xy,⟨r,j,zr,ij,rj⟩,uv⟩
  have hj := (bza_value w hp hi).2.1 a b c d j ha hb hc hd ij
  exact ⟨u,v,xy,⟨j,r,ij,zr,aq_comm w rj (am_star_axis w (whole_real w hj))⟩,uv⟩

/-- Exchange the two products of pairs. -/
theorem bza_unpaired_turn (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hz : rc_count Q e o z) (hi : rc_count Q e o i)
    (read : BZaSum Q e o p (BZaFour Q e o p x y z i) s) :
    BZaSum Q e o p (BZaFour Q e o p z i x y) s := by
  have data := bza_times w (bza_value w hp hz) (bza_value w hp hi)
  refine bza_unpaired_transfer w ?_ read
  rintro a b c d t ha hb hc hd ⟨u,v,xy,zi,uv⟩
  have hv := data.2.1 a b c d v ha hb hc hd zi
  exact ⟨v,u,zi,xy,aq_comm w uv (am_star_axis w (whole_real w hv))⟩

#print axioms bza_unpaired_transfer
#print axioms bza_unpaired_flip
#print axioms bza_unpaired_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
