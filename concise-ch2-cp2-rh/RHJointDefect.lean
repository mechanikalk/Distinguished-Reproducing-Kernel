import RHTwoFive
import RHLocalDiamond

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

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- Two primes built from one unit and turn. Reading the diamond at
    arbitrary local shifts gives a joint reality test. The statement
    retains the possible exchange of the readings under conjugation. -/
def TwoFiveLaws (Q : X → X → Prop) (e o i : X) (S : X → Prop)
    (K L : X → X → X → Prop) : Prop :=
  (∀ n z a b, am_star Q e o n n → Aligned Q e b → SplitAt Q e o n z a b →
    (am_star Q e o z z ↔ (am_star Q e o a a ∧ am_star Q e o b b) ∨ am_star Q e o a b)) ∧
  ∃ p q n m d b, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i q ∧
    IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧
    PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q m ∧ am_mul Q e o q p b ∧
    (∀ x y, PositivePower Q e o n x → PositivePower Q e o m y → ¬ SameRow Q x y) ∧
    ∀ z t, Aligned Q e z → Aligned Q e t → ∃ j k A B J N T s,
      IntrinsicSum Q n z j ∧ IntrinsicSum Q j e A ∧
      IntrinsicSum Q m t k ∧ IntrinsicSum Q k e B ∧
      am_mul Q e o B A J ∧ IntrinsicSum Q n m N ∧ IntrinsicSum Q T N J ∧
      IntrinsicSum Q A B s ∧
      LocalOffset Q e o S K L z t p b m T ∧ LocalOffset Q e o S K L t z q b n T ∧
      ((am_star Q e o s s ∧ am_star Q e o T T) ↔
        (am_star Q e o z z ∧ am_star Q e o t t) ∨ am_star Q e o A B)

theorem two_five_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    TwoFiveLaws Q e o i S K L := by
  obtain ⟨p,q,n,m,d,ei,two,ni,four,five,hp,hq,pn,qm,apart⟩ := two_five w pin hi
  obtain ⟨b,qp,_⟩ := am_total w (gaussian_axis w hq.1) p
  refine ⟨fun _ _ _ _ => split_real w pin,p,q,n,m,d,b,ei,two,ni,four,five,hp,hq,pn,qm,qp,apart,?_⟩
  intro z t rz rt
  have g := an_group w
  obtain ⟨j,rj,nz,_⟩ := ah_sum w (norm_aligned w pn) rz
  obtain ⟨k,rk,mt,_⟩ := ah_sum w (norm_aligned w qm) rt
  obtain ⟨A,rA,ja,_⟩ := ah_sum w rj am_unit
  obtain ⟨B,rB,kb,_⟩ := ah_sum w rk am_unit
  obtain ⟨J,ba,_⟩ := am_total w rB A
  obtain ⟨N,nm⟩ := g.reversible.toProbeSum.total n m
  obtain ⟨T,nt⟩ := g.reversible.onto N J
  obtain ⟨s,sum⟩ := g.reversible.toProbeSum.total A B
  have tr := an_swap w nt
  have pq := aq_comm w qp (gaussian_axis w hp.1)
  have nn := ap_star_add w am_star_one am_star_one two two
  have dd := ap_star_add w nn nn four four
  have mm := ap_star_add w dd am_star_one five five
  exact ⟨j,k,A,B,J,N,T,s,nz,ja,mt,kb,ba,nm,tr,sum,
    local_offset w pin hi eq k' l' hp hq pn qm qp rz rt nz ja mt kb ba nm tr,
    local_offset w pin hi eq k' l' hq hp qm pn pq rt rz mt kb nz ja (aq_comm w ba rA) (an_swap w nm) tr,
    diamond_real w pin nn mm nz ja mt kb rA ba nm tr sum⟩

#print axioms two_five_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
