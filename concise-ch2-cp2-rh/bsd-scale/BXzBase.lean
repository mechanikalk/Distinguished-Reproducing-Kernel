import BXyReturn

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

/-- Follow the square and cube of a single rational multiplier.
    The last two factors are its fourth and sixth powers. -/
def BXzScale (Q : X → X → Prop) (e o A B E J r a b c d : X) : Prop :=
  ZRational Q e o r ∧ ¬ SameRow Q r o ∧
  am_mul Q e o r r a ∧ am_mul Q e o r a b ∧
  am_mul Q e o a a c ∧ am_mul Q e o b b d ∧
  am_mul Q e o c A E ∧ am_mul Q e o d B J

theorem bxz_cube (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d) : am_mul Q e o a c d := by
  obtain ⟨_,_,rr,ra,aa,bb,_⟩ := ch
  obtain ⟨_,ac,_⟩ := am_total w (ad_axis w aa) c
  exact am_move w ac am_refl am_refl (am_congr w (aq_quad w rr aa ra ra ac) bb am_refl am_refl)

/-- The two faces give one signed discrepancy. The same multiplier
    applies to its value at rational points and on whole cells. -/
theorem bxz_error (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (ha : am_mul Q e o a x u) (hb : am_mul Q e o b y v) (hd : am_mul Q e o d z t)
    (err : BUError Q e o A B x y z) : BUError Q e o E J u v t := by
  obtain ⟨i,j,k,l,m,xi,Ax,ij,kB,yy,mz⟩ := err
  have ac := bxz_cube w ch
  obtain ⟨_,_,_,_,aa,bb,cA,dB⟩ := ch
  obtain ⟨i₁,di,_⟩ := am_total w (ad_axis w hd) i
  obtain ⟨j₁,dj,_⟩ := am_total w (ad_axis w hd) j
  obtain ⟨k₁,dk,_⟩ := am_total w (ad_axis w hd) k
  obtain ⟨l₁,dl,_⟩ := am_total w (ad_axis w hd) l
  obtain ⟨m₁,dm,_⟩ := am_total w (ad_axis w hd) m
  exact ⟨i₁,j₁,k₁,l₁,m₁,hs_cube_product w ⟨c,aa,ac⟩ xi ha di,
    aq_quad w (aq_comm w ac (ad_axis w cA)) Ax cA ha dj,
    ag_distrib w ij di dj dk,ag_distrib w kB dk dB dl,
    aq_quad w bb yy hb hb dm,ag_distrib w mz dm hd dl⟩

#print axioms BXzScale
#print axioms bxz_cube
#print axioms bxz_error
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
