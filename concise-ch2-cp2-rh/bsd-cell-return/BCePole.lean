import BUlReturn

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

/-- If d clears x away from the prime, a witness a = b (n x)
    would give d a = (b n) (d x). The prime would divide d or a. -/
theorem bce_disjoint (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (clear : BPoClear Q e o n x) :
    ¬ BPoAt Q e o n n x := by
  obtain ⟨d,c,hd,od,dx,hc⟩ := clear
  rintro ⟨u,b,a,nx,hb,bu,ha,oa⟩
  obtain ⟨k,bn,_⟩ := am_total w (ad_axis w bu) n
  obtain ⟨t,da,_⟩ := am_total w (ad_axis w dx) a
  have kc := packet_commute w dx (am_compose w bn nx bu) da
  have ek : BPEven Q e o n k := ⟨b,hb,aq_comm w bn (cd_axis w prime.1)⟩
  exact (bp_even_product w prime hd ha da (bp_even_times w ek hc kc)).elim od oa

theorem bce_pole (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hx : ZRational Q e o x) :
    BPoAt Q e o n n x ∨ ¬ BPoAt Q e o n n x := by
  rcases bpo_either w prime hx with hit | clear
  · exact .inl hit
  exact .inr (bce_disjoint w prime clear)

#print axioms bce_disjoint
#print axioms bce_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
