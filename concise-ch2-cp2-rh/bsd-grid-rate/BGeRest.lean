import BGeRows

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

/-- The two constant contributions cancel on each positive input.
    Hence the sum of the residuals is b times the original reading. -/
theorem bge_rest (w : rw_marked Q e o f M D P)
    (left : BOData Q e o F) (right : BOData Q e o G) (data : BOData Q e o H)
    (ha : Whole Q e o a) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (add : BGeAdd Q e o F G H) (rate : BGeRate Q e o a b F)
    (az : IntrinsicSum Q a c o) : BOThin Q e o H ↔ BGeRate Q e o c b G := by
  obtain ⟨R,src,thin,first⟩ := rate
  obtain ⟨T,out,mul⟩ := bge_mul w data (show Whole Q e o b from .inl hb)
  have same : ∀ S, BOData Q e o S → BGeResidual Q e o c b G S →
      (BOThin Q e o S ↔ BOThin Q e o H) := by
    intro S aux second
    refine Iff.trans (bin_thin w src aux out ?_ thin) (bsl_scale w data out (.inl hb) nb mul)
    intro n r s t hn nn nr ns nt
    obtain ⟨x,nx⟩ := left.1 n hn nn
    obtain ⟨y,ny⟩ := right.1 n hn nn
    obtain ⟨z,nz⟩ := data.1 n hn nn
    obtain ⟨u,bx,_⟩ := am_total w (cd_axis w hb) x
    obtain ⟨v,by',_⟩ := am_total w (cd_axis w hb) y
    have uv := ag_distrib w (add n x y z hn nn nx ny nz) bx by' (mul n z t hn nn nz nt)
    have va := ro_back w (second n y s v hn nn ny ns by') (an_swap w az)
    exact az_rotate w (first n x r u hn nn nx nr bx) (an_swap w va) uv
  constructor
  · intro small
    obtain ⟨S,aux,second⟩ := bge_residual w right (whole_neg w ha az)
      (show Whole Q e o b from .inl hb)
    exact ⟨S,aux,(same S aux second).mpr small,second⟩
  rintro ⟨S,aux,small,second⟩
  exact (same S aux second).mp small

#print axioms bge_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
