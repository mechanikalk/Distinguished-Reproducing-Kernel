import BRcReturn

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
variable {E₀ : X → Prop}

/-- The mixed term is bounded by the square of the larger factor.
    Both squares use the original signed input and the given scale. -/
theorem ben_young (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hB : rc_count Q e o B) (hx : rc_count Q e o x)
    (size : SameRow Q p x ∨ IntrinsicSum Q x p o)
    (bB : am_mul Q e o b B k) (kx : am_mul Q e o k x l)
    (BB : am_mul Q e o B B r) (bb : am_mul Q e o b b s)
    (pp : am_mul Q e o p p a) (sa : am_mul Q e o s a u)
    (ru : IntrinsicSum Q r u y) : Within Q e o l y := by
  have xx : am_mul Q e o x x a := by
    rcases size with px|xp
    · exact am_move w pp px px am_refl
    exact bs_neg_sq w pp (an_swap w xp)
  obtain ⟨v,hv,bx⟩ := cd_mul w hb hx
  have vv := rr_square_product w bb xx bx sa
  have Bv := bhc_assoc w (aq_comm w bB (cd_axis w hB)) bx kx
  obtain ⟨d,hd,lo|hi⟩ := rc_distance w hv hB
  · exact within_trans w (be_mono w hB ⟨d,hd,lo⟩ Bv BB)
      ⟨u,count_mul w hv hv vv,ru⟩
  exact within_trans w (be_mono w hv ⟨d,hd,hi⟩ (aq_comm w Bv (cd_axis w hv)) vv)
    ⟨r,count_mul w hB hB BB,an_swap w ru⟩

#print axioms ben_young
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
