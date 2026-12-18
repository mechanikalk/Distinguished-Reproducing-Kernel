import RHResidualEdge

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {A B C E : X → X → Prop}

/-- Pull the requested output back through the surjective motion. Its
    preimage agrees with x on rows by cancellation, so it too belongs
    to the Gaussian lattice. This avoids identifying scalar names. -/
theorem residual_entry (w : rw_marked Q e o f M D P)
    (eq : ∀ z, S z ↔ Gaussian Q e o i z) (pair : pmv_pair Q A B) (ea : A e a) :
    Moved S A y ↔ ∃ x, Gaussian Q e o i x ∧ am_mul Q e o a x y := by
  constructor
  · rintro ⟨x,hx,xy⟩
    exact ⟨x,(eq x).mp hx,am_of (am_exact w pair) ea xy⟩
  rintro ⟨x,hx,xy⟩
  obtain ⟨u,uy⟩ := pair.1.2.1 y
  have xu := (am_cancel w (mark_live w pair ea) xy (am_of (am_exact w pair) ea uy)).mpr am_refl
  exact ⟨u,(eq u).mpr (gaussian_move w hx xu),uy⟩

theorem residual_order (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (pair : pmv_pair Q A B) (ea : A e a) (other : pmv_pair Q C E) (ec : C e c) :
    Inside (Moved S A) (Moved S C) ↔ ∃ u, Gaussian Q e o i u ∧ am_mul Q e o c u a := by
  constructor
  · intro sub
    exact (residual_entry w eq other ec).mp (sub ⟨e,(eq e).mpr (unit_one w hi).1,ea⟩)
  rintro ⟨u,hu,cu⟩ y ⟨x,sx,xy⟩
  obtain ⟨v,ux,_⟩ := am_total w (gaussian_axis w hu) x
  obtain ⟨z,cv,_⟩ := am_total w (ad_axis w cu) v
  have yz := am_assoc w cu ux (am_of (am_exact w pair) ea xy) cv
  exact (residual_entry w eq other ec).mpr
    ⟨v,gaussian_mul w hi hu ((eq x).mp sx) ux,am_move w cv am_refl am_refl (am_rev yz)⟩

/-- A cover multiplies the parent mark by a single prime. The parent
    itself need not lie inside the original walk. -/
theorem residual_cover (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (pair : pmv_pair Q A B) (ea : A e a) (other : pmv_pair Q C E) (ec : C e c) :
    CoverImage Q S (Moved S A) (Moved S C) ↔
      ∃ p, PrimeEquation Q e o i p ∧ am_mul Q e o p a c := by
  have na := mark_live w pair ea
  have nc := mark_live w other ec
  have ca := residual_order w hi eq other ec pair ea
  have ac := residual_order w hi eq pair ea other ec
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
    have cf := (residual_order w hi eq other ec mid eb).mpr ⟨y,hy,by'⟩
    have fa := (residual_order w hi eq mid eb pair ea).mpr ⟨x,hx,ax⟩
    rcases ends F G mid cf fa with fc|af
    · exact .inr ((reverse_factor w nb hy by').mp
        ((residual_order w hi eq mid eb other ec).mp fc))
    exact .inl ((reverse_factor w na hx ax).mp
      ((residual_order w hi eq pair ea mid eb).mp af))
  rintro ⟨p,prime,pa⟩
  have atom := (prime_iff_atom w hi).mp prime
  have ap := aq_comm w pa (ad_axis w (am_of (am_exact w pair) ea ea))
  refine ⟨⟨ca.mpr ⟨p,atom.1,ap⟩,
    fun back => atom.2.2.1 ((reverse_factor w na atom.1 ap).mp (ac.mp back))⟩,?_⟩
  intro F G mid cf fa
  obtain ⟨b,eb⟩ := mid.1.1 e
  obtain ⟨x,hx,ax⟩ := (residual_order w hi eq mid eb pair ea).mp fa
  obtain ⟨y,hy,by'⟩ := (residual_order w hi eq other ec mid eb).mp cf
  obtain ⟨v,xy,_⟩ := am_total w (gaussian_axis w hx) y
  obtain ⟨t,av,_⟩ := am_total w (ad_axis w ap) v
  have vp := (am_cancel w na av ap).mpr (am_rev (am_assoc w ax xy by' av))
  rcases atom.2.2.2 x y hx hy (am_move w xy am_refl am_refl vp) with ux|uy
  · exact .inr ((residual_order w hi eq pair ea mid eb).mpr
      ((reverse_factor w na hx ax).mpr ux))
  exact .inl ((residual_order w hi eq mid eb other ec).mpr
    ((reverse_factor w (mark_live w mid eb) hy by').mpr uy))

theorem residual_prime_iff (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o) :
    CoverStep Q e S x y ↔ ∃ p, PrimeEquation Q e o i p ∧ am_mul Q e o p x y := by
  constructor
  · rintro ⟨A,B,C,E,p,ex,q,ey,edge⟩
    exact (residual_cover w hi eq p ex q ey).mp edge
  rintro ⟨p,hp,px⟩
  have ny := fun h => ((am_zero w px).mp h).elim hp.2.1 nx
  obtain ⟨A,B,pair,ex⟩ := (ra_axis w (gaussian_axis w hx)).resolve_left nx
  obtain ⟨C,E,other,ey⟩ := (ra_axis w (gaussian_axis w (gaussian_mul w hi hp.1 hx px))).resolve_left ny
  exact ⟨A,B,C,E,pmv_of pair,ex,pmv_of other,ey,
    (residual_cover w hi eq (pmv_of pair) ex (pmv_of other) ey).mpr ⟨p,hp,px⟩⟩

#print axioms residual_entry
#print axioms residual_order
#print axioms residual_cover
#print axioms residual_prime_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
