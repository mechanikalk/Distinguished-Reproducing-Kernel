import BPyBand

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

/-- If every prime power outside the support gives a positive reading,
    so does each positive input avoiding that support. Split off a
    complete prime power so the factor rule applies to the cofactor. -/
theorem bpy_product (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (fac : BBFactors Q e o G)
    (primes : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      ∀ k a x, rpow_at Q e o p k a → G a x → rc_count Q e o x ∧ ¬ SameRow Q x o) :
    ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → BSpAvoid Q e o t n → G n x →
      rc_count Q e o x ∧ ¬ SameRow Q x o := by
  intro n x hn nn avoid nx
  refine row_count_descent w (fun n => ¬ SameRow Q n o → BSpAvoid Q e o t n →
    ∀ x, G n x → rc_count Q e o x ∧ ¬ SameRow Q x o) ?_ hn nn avoid x nx
  intro n hn ih nn avoid x nx
  rcases hs_row_cases w n e with ne|ne
  · have ex := data.2.2 e n e x (count_one w) (am_one_live w) (am_rev ne) unit nx
    exact ⟨count_move w (count_one w) ex,fun xo => am_one_live w (am_trans ex xo)⟩
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  obtain ⟨k,b,j,block⟩ := bx_block_exists w hn nn hp pn
  obtain ⟨hb,nb,_,_,_,_,_,drop⟩ := bx_block_info w block
  obtain ⟨_,_,pow,hj,pj,bj⟩ := block
  have nj := fun jo => pj (cd_zero w hp.1 jo)
  have jn : CountDvd Q e o j n := ⟨b,hb,aq_comm w bj (cd_axis w hj)⟩
  obtain ⟨u,bu⟩ := data.1 b hb nb
  obtain ⟨v,jv⟩ := data.1 j hj nj
  obtain ⟨hu,nu⟩ := primes p hp (avoid p hp pn) k b u pow bu
  obtain ⟨hv,nv⟩ := ih j hj drop nj (fun q hq qj => avoid q hq (cd_trans w qj jn)) v jv
  have uv := fac p k b j n u v x hp pow hj pj bj bu jv nx
  exact ⟨count_mul w hu hv uv,aq_live w uv nu nv⟩

#print axioms bpy_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
