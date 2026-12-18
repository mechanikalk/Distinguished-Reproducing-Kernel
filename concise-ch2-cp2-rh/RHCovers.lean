import RHUnique
import RHImmediate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C E : X → X → Prop} {S : X → Prop}

/-- U lies strictly inside T. Every paired image of S between them
    coincides with one of the two endpoints. -/
def CoverImage (Q : X → X → Prop) (S T U : X → Prop) : Prop :=
  StrictPart U T ∧ ∀ F G, pmv_pair Q F G →
    Inside U (Moved S F) → Inside (Moved S F) T →
      Inside (Moved S F) U ∨ Inside T (Moved S F)

/-- A cover multiplies the parent mark by a single prime. The parent
    itself need not lie inside the original walk. -/
theorem image_cover (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (pair : pmv_pair Q A B) (ea : A e a) (other : pmv_pair Q C E) (ec : C e c) :
    CoverImage Q S (Moved S A) (Moved S C) ↔
      ∃ p, PrimeEquation Q e o i p ∧ am_mul Q e o p a c := by
  have na := mark_live w pair ea
  have nc := mark_live w other ec
  have ca := image_order w pin hi eq other ec pair ea
  have ac := image_order w pin hi eq pair ea other ec
  constructor
  · rintro ⟨⟨sub,strict⟩,ends⟩
    obtain ⟨p,hp,ap⟩ := ca.mp sub
    refine ⟨p,(prime_iff_atom w hi).mpr ?_,aq_comm w ap (gaussian_axis w hp)⟩
    refine ⟨hp,fun po => nc ((am_zero w ap).mpr (.inr po)),
      fun unit => strict (ac.mpr ((reverse_factor w na hp ap).mpr unit)),?_⟩
    intro x y hx hy xy
    obtain ⟨b,ax,_⟩ := am_total w (ad_axis w ap) x
    have by' := am_compose w ax xy ap
    have nb : ¬ SameRow Q b o := fun bo => nc ((am_zero w by').mpr (.inl bo))
    obtain ⟨F,G,raw,eb⟩ :=
      (ra_axis w (am_closed w ax (gaussian_axis w hx))).resolve_left nb
    have mid := pmv_of raw
    have cf := (image_order w pin hi eq other ec mid eb).mpr ⟨y,hy,by'⟩
    have fa := (image_order w pin hi eq mid eb pair ea).mpr ⟨x,hx,ax⟩
    rcases ends F G mid cf fa with fc|af
    · exact .inr ((reverse_factor w nb hy by').mp
        ((image_order w pin hi eq mid eb other ec).mp fc))
    exact .inl ((reverse_factor w na hx ax).mp
      ((image_order w pin hi eq pair ea mid eb).mp af))
  rintro ⟨p,prime,pa⟩
  have atom := (prime_iff_atom w hi).mp prime
  have ap := aq_comm w pa (ad_axis w (am_of (am_exact w pair) ea ea))
  refine ⟨⟨ca.mpr ⟨p,atom.1,ap⟩,
    fun back => atom.2.2.1 ((reverse_factor w na atom.1 ap).mp (ac.mp back))⟩,?_⟩
  intro F G mid cf fa
  obtain ⟨b,eb⟩ := mid.1.1 e
  obtain ⟨x,hx,ax⟩ := (image_order w pin hi eq mid eb pair ea).mp fa
  obtain ⟨y,hy,by'⟩ := (image_order w pin hi eq other ec mid eb).mp cf
  obtain ⟨v,xy,_⟩ := am_total w (gaussian_axis w hx) y
  obtain ⟨t,av,_⟩ := am_total w (ad_axis w ap) v
  have vp := (am_cancel w na av ap).mpr (am_rev (am_assoc w ax xy by' av))
  rcases atom.2.2.2 x y hx hy (am_move w xy am_refl am_refl vp) with ux|uy
  · exact .inr ((image_order w pin hi eq pair ea mid eb).mpr
      ((reverse_factor w na hx ax).mpr ux))
  exact .inl ((image_order w pin hi eq mid eb other ec).mpr
    ((reverse_factor w (mark_live w mid eb) hy by').mpr uy))

#print axioms image_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
