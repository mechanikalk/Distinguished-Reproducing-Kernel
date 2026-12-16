import SignedRayUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- The chosen middle and final names may be replaced by arbitrary
    representatives of their rows. The two occurrences of the common
    column use literally the same name. -/
theorem hs_ray_place (p : sc_pair Q H G) (ei : H e i) (ik : H i k)
    (iu : SameRow Q i u) (kt : SameRow Q k t) :
    ∃ v, (∃ A B, pmv_pair Q A B ∧ A e u ∧ B v e) ∧
         (∃ A B, pmv_pair Q A B ∧ A u t ∧ B v e) := by
  obtain ⟨W,h,sat⟩ := ge_saturate p
  obtain ⟨a,ua⟩ := p.1.1 u
  obtain ⟨v,ve⟩ := p.2.1.2.1 e
  have ka := rw_pair_congr p ik ua iu
  have at' : SameRow Q a t := fun x => (ka x).symm.trans (kt x)
  exact ⟨v,⟨W,G,pmv_of h,sat _ _ _ ei iu,ve⟩,W,G,pmv_of h,sat _ _ _ ua at',ve⟩

/-- Even two independently supplied motions with a shared column
    produce one of the two signs. The target is forced onto the axis. -/
theorem hs_ray_sign (frame : hs_ray_frame Q e z d R N)
    (w : rw_marked Q i o f M D P) (ij : IntrinsicSum Q i j o)
    (p : sc_pair Q H G) (ei : H e i) (ik : H i k) (ke : Q k e)
    (te : Q t e) (m : pmv_pair Q A B) (eu : A e u) (ve : B v e)
    (n : pmv_pair Q U V) (ut : U u t) (ve' : V v e) :
    Aligned Q e t ∧ (SameRow Q i u ∨ SameRow Q j u) := by
  obtain ⟨sym,zero,rot,_,_,_,_,_,test⟩ := frame
  have off := hs_ray_outside rot test ke
  obtain ⟨a,ua⟩ := m.1.1 u
  have at' := hs_orbit_agree sym (fun al => hs_orbit_axes zero test al) off m n ve ve' ua ut
  obtain ⟨W,h,sat⟩ := ge_saturate (am_exact w m)
  have sq := hs_ray_square w p ei ik ke h (sat _ _ _ eu am_refl) (sat _ _ _ ua at') te
  have et : Aligned Q e t := (pmv_join m n).1.aligned ⟨u,eu,ut⟩
  refine ⟨et,?_⟩
  rcases an_order_two w sq with iu|opp
  · exact .inl iu
  exact .inr (an_unique w ij opp)

/-- Starting from a direction with no chosen level, locate a
    contact and exactly two middle rows. The same two rows work for
    every representative of the contact. Both support the solution. -/
theorem hs_ray_middles (frame : hs_ray_frame Q e o f R N)
    (some : ¬ ∀ x y, Aligned Q x y → ¬ Q x y) :
    ∃ i j k z d M D P, rw_marked Q i z d M D P ∧ IntrinsicSum Q i j z ∧
      ¬ SameRow Q i j ∧ Aligned Q e k ∧ Q k e ∧
      (∀ t, Q t e → ∀ u,
        (∃ v, (∃ A B, pmv_pair Q A B ∧ A e u ∧ B v e) ∧
              (∃ A B, pmv_pair Q A B ∧ A u t ∧ B v e)) ↔
          Aligned Q e t ∧ (SameRow Q i u ∨ SameRow Q j u)) ∧
      ∀ u, SameRow Q i u ∨ SameRow Q j u →
        ap_value Q i z u u i ∧ ∃ K L, rax_solution Q u K L := by
  obtain ⟨i,k,H,G,p,ei,ik,ke,z,d,M,D,P,w⟩ := hs_ray_normal frame some
  obtain ⟨j,ij,_⟩ := (an_group w).inverse i
  have ek : Aligned Q e k := (sc_join p p).1.aligned ⟨i,ei,ik⟩
  refine ⟨i,j,k,z,d,M,D,P,w,ij,an_distinct w ij,ek,ke,?_,fun _ => hs_ray_unit w ij⟩
  intro t te u
  constructor
  · rintro ⟨v,⟨A,B,m,eu,ve⟩,U,V,n,ut,ve'⟩
    exact hs_ray_sign frame w ij p ei ik ke te m eu ve n ut ve'
  rintro ⟨et,sign⟩
  have kt := ge_touch (un_along p.1 ik (un_along p.1 ei et)) ke te
  rcases sign with iu|ju
  · exact hs_ray_place p ei ik iu kt
  obtain ⟨A,B,q,ej,jk⟩ := hs_ray_other w ij p ei ik
  exact hs_ray_place q ej jk ju kt

#print axioms hs_ray_place
#print axioms hs_ray_sign
#print axioms hs_ray_middles
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
