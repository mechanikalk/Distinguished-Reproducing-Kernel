import SignedRayGrid
import InterTables
import UnitSelect
import UnitMeasure
import UnitReturn
import ReturnArithmeticNegation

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

/-- Use the earlier normalization only after constructing the
    unscaled grid. It returns a point between e and its axial contact.
    The chart can choose a different representative of the origin. -/
theorem hs_ray_normal (frame : hs_ray_frame Q e o f R N)
    (some : ¬ ∀ x y, Aligned Q x y → ¬ Q x y) :
    ∃ i k H G, sc_pair Q H G ∧ H e i ∧ H i k ∧ Q k e ∧ rw_at Q i := by
  obtain ⟨M,P,raw⟩ := hs_ray_grid frame some
  obtain ⟨a,b,_,_,_,w⟩ := ixc_pointed.mp ⟨o,f,M,P,raw⟩
  obtain ⟨i,k,H,G,p,ei,ik,ke,j,S,T,_,marked⟩ := un_select w
  exact ⟨i,k,H,G,p,ei,ik,ke,a,j,S,_,T,marked⟩

/-- Compare any second two-step path to the normalizing path.
    In the recovered chart let b be the image of i by the second
    motion. Then b times e gives u, and b times u gives the axial
    contact. Multiplying that contact by e gives the unit i. -/
theorem hs_ray_square (w : rw_marked Q i o f M D P)
    (p : sc_pair Q H G) (ei : H e i) (ik : H i k) (ke : Q k e)
    (q : sc_pair Q A B) (eu : A e u) (ut : A u t) (te : Q t e) :
    am_mul Q i o u u i := by
  have iu := un_along p.1 ei (LineMotion.aligned q.1 eu)
  have et : Aligned Q e t := (sc_join q q).1.aligned ⟨u,eu,ut⟩
  have kt := un_along p.1 ik (un_along p.1 ei et)
  have tk := ge_touch (total_aligned_flip kt) te ke
  obtain ⟨b,ib⟩ := q.1.1 i
  have ub := ah_reverse w iu (am_of q ib ut)
  have uk := am_move w ub am_refl am_refl tk
  obtain ⟨v,uu,_⟩ := am_total w iu u
  have iv := am_assoc w uk (am_of q ib eu) (am_of p ik ei) uu
  exact am_move w uu am_refl am_refl (am_rev iv)

/-- Moving both inputs to their opposites is a symmetry of Q. -/
theorem hs_ray_neg (w : rw_marked Q i o f M D P) : Bridge Q Q (po_neg Q o) := by
  have p := (an_map w).1
  exact ⟨p.1.1,p.1.2.1,p.2.2⟩

/-- Both possible signs have the same unit norm and support both
    tables on the original contact relation. -/
theorem hs_ray_unit (w : rw_marked Q i o f M D P) (ij : IntrinsicSum Q i j o)
    (sign : SameRow Q i u ∨ SameRow Q j u) :
    ap_value Q i o u u i ∧ ∃ K L, rax_solution Q u K L := by
  have marked : rw_at Q i := ⟨o,f,M,D,P,w⟩
  have atU : rw_at Q u := by
    apply (un_transitive marked).mpr
    rcases sign with iu|ju
    · have id : Bridge Q Q Eq :=
        ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,fun h g => by cases h; cases g; exact Iff.rfl⟩
      exact ⟨_,un_turn_bridge id w.1,i,rfl,iu⟩
    exact ⟨_,un_turn_bridge (hs_ray_neg w) w.1,j,ij,ju⟩
  exact ⟨(un_mark_norm w).mp atU,un_support.mp atU⟩

/-- Replace the first motion by its composite with negation. Both
    steps have the opposite sign, leaving the final contact unchanged. -/
theorem hs_ray_other (w : rw_marked Q i o f M D P) (ij : IntrinsicSum Q i j o)
    (p : sc_pair Q H G) (ei : H e i) (ik : H i k) :
    ∃ A B, sc_pair Q A B ∧ A e j ∧ A j k := by
  obtain ⟨a,ja⟩ := p.1.1 j
  obtain ⟨z,oz⟩ := p.1.1 o
  have zo := (am_fixed_zero w p oz).mp am_refl
  have ak := (ag_rows w am_refl am_refl zo).mp (ag_linear w p ja ik oz (an_swap w ij))
  exact ⟨_,_,sc_join p (an_map w).1,⟨i,ei,ij⟩,a,ja,ak⟩

#print axioms hs_ray_normal
#print axioms hs_ray_square
#print axioms hs_ray_neg
#print axioms hs_ray_unit
#print axioms hs_ray_other
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
