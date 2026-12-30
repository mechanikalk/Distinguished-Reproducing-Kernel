import RHIndexMatrix
import RHIndexSpectrum
import RHIndexWalk

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d t x y : X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {i j : ι} {U F : ι → ι → X → Prop}
variable {G : ι → ι → X → X → Prop}

/-- Conjugate sums by matching the individual readings. -/
theorem index_sum_star (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    {u v : ι → X → Prop} (one : H u x) (two : H v y)
    (step : ∀ i a b, I i → u i a → v i b → am_star Q e o a b) :
    am_star Q e o x y := by
  refine sum (fun S L => (∀ i a b, S i → u i a → v i b → am_star Q e o a b) →
    ∀ x y, L u x → L v y → am_star Q e o x y) ?_ ?_ step x y one two
  · intro _ a b ha hb
    cases ha
    cases hb
    exact am_star_zero
  rintro S L i ih _ all a b ⟨p,q,hp,hq,pq⟩ ⟨r,s,hr,hs,rs⟩
  exact ap_star_add w (ih (fun j k l hj => all j k l (.inl hj)) p r hp hr)
    (all i q s (.inr rfl) hq hs) pq rs

/-- Taking the adjoint reverses the order of two Hermitian factors. -/
theorem index_product_adjoint (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (hu : ∀ i j x y, I i → I j → U i j x → U j i y → am_star Q e o x y)
    (hf : ∀ i j x y, I i → I j → F i j x → F j i y → am_star Q e o x y)
    (hi : I i) (hj : I j) (one : IndexProduct Q e o H U F i j x)
    (two : IndexProduct Q e o H F U j i y) : am_star Q e o x y := by
  unfold IndexProduct at one two
  refine index_sum_star w sum one two ?_
  rintro k a b hk ⟨_,_,u,r,m⟩ ⟨_,_,s,v,n⟩
  have uv := hu i k _ _ hi hk u v
  exact ac_star_product w uv (hf k j _ _ hk hj r s) m
    (aq_comm w n (am_star_axis w (am_star_rev w uv)))

/-- Move the first factor of a power to the end by repeated reassociation. -/
theorem index_power_commute (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H)
    (axis : ∀ i j x, I i → I j → U i j x → Aligned Q e x)
    (total : ∀ i j, I i → I j → ∃ x, U i j x)
    (single : ∀ i j x y, I i → I j → U i j x → U i j y → SameRow Q x y)
    (power : IndexPower Q e o H U F G) :
    ∀ i j x, I i → I j → IndexProduct Q e o H U F i j x → IndexProduct Q e o H F U i j x := by
  refine (power (fun L W => IndexPower Q e o H U L W ∧
    (∀ i j x, I i → I j → IndexProduct Q e o H U L i j x → IndexProduct Q e o H L U i j x))
      ⟨index_power_one,fun _ _ _ _ _ h => h⟩ ?_).2
  intro L W prev
  refine ⟨index_power_next prev.1,?_⟩
  intro i j x hi hj h
  have right : IndexProduct Q e o H U (IndexProduct Q e o H L U) i j x := by
    unfold IndexProduct at h ⊢
    refine index_map sum h ?_
    rintro k z hk ⟨a,b,u,ul,m⟩
    exact ⟨a,b,u,prev.2 k j b hk hj ul,m⟩
  have al : ∀ i j x, I i → I j → L i j x → Aligned Q e x :=
    fun _ _ _ => index_power_axis w sum axis prev.1
  have sl : ∀ i j x y, I i → I j → L i j x → L i j y → SameRow Q x y :=
    fun _ _ _ _ => index_power_single w sum single prev.1
  have next := index_power_next prev.1
  have au : ∀ i j x, I i → I j → IndexProduct Q e o H U L i j x → Aligned Q e x :=
    fun _ _ _ => index_power_axis w sum axis next
  have tu : ∀ i j, I i → I j → ∃ x, IndexProduct Q e o H U L i j x :=
    fun _ _ => index_power_total w sum axis total next
  obtain ⟨y,left⟩ := index_product_total w sum au tu total hi hj
  have same := index_product_assoc w pin sum single sl single al axis hi hj left right
  have eq : x = y := pin (rw_exact pin (index_product_axis w sum axis hi hj left)) (am_rev same)
  cases eq
  exact left

theorem index_hermitian_axis (w : rw_marked Q e o f M D P)
    (total : ∀ i j, I i → I j → ∃ x, U i j x)
    (herm : ∀ i j x y, I i → I j → U i j x → U j i y → am_star Q e o x y) :
    ∀ i j x, I i → I j → U i j x → Aligned Q e x := by
  intro i j x hi hj h
  obtain ⟨y,g⟩ := total j i hj hi
  exact am_star_axis w (herm i j x y hi hj h g)

/-- A total Hermitian graph supplies axis-valued readings and uniqueness
    through its opposite entries. Its positive powers are Hermitian. -/
theorem index_power_hermitian (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H)
    (total : ∀ i j, I i → I j → ∃ x, U i j x)
    (herm : ∀ i j x y, I i → I j → U i j x → U j i y → am_star Q e o x y)
    (power : IndexPower Q e o H U F G) :
    ∀ i j x y, I i → I j → F i j x → F j i y → am_star Q e o x y := by
  have axis := index_hermitian_axis w total herm
  have single : ∀ i j x y, I i → I j → U i j x → U i j y → SameRow Q x y := by
    intro i j x y hi hj h g
    obtain ⟨z,r⟩ := total j i hj hi
    exact am_star_congr w (herm j i z x hj hi r h) (herm j i z y hj hi r g) am_refl
  refine (power (fun L W => IndexPower Q e o H U L W ∧
    (∀ i j x y, I i → I j → L i j x → L j i y → am_star Q e o x y))
      ⟨index_power_one,herm⟩ ?_).2
  intro L W prev
  refine ⟨index_power_next prev.1,?_⟩
  intro i j x y hi hj h g
  exact index_product_adjoint w sum herm prev.2 hi hj h
    (index_power_commute w pin sum axis total single prev.1 j i y hj hi g)

theorem index_power_real (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H)
    (total : ∀ i j, I i → I j → ∃ x, U i j x)
    (herm : ∀ i j x y, I i → I j → U i j x → U j i y → am_star Q e o x y)
    (power : IndexPower Q e o H U F G) (trace : H (fun i => F i i) t) :
    am_star Q e o t t :=
  index_trace_real w sum (T:=F) trace (index_power_hermitian w pin sum total herm power)

/-- The same real trace is read directly by summing closed walks. -/
theorem index_walk_real (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H)
    (total : ∀ i j, I i → I j → ∃ x, U i j x)
    (herm : ∀ i j x y, I i → I j → U i j x → U j i y → am_star Q e o x y)
    (power : IndexPower Q e o H U F G) (trace : H (fun i => G i i e) t) :
    am_star Q e o t t := by
  have axis := index_hermitian_axis w total herm
  exact index_power_real w pin sum total herm power ((index_walk_trace w pin sum axis power).mpr trace)

#print axioms index_sum_star
#print axioms index_product_adjoint
#print axioms index_power_commute
#print axioms index_hermitian_axis
#print axioms index_power_hermitian
#print axioms index_power_real
#print axioms index_walk_real
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
