import RHLocalPath
import RHMixedGap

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
variable {A B N J T : X}

/-- A realized route and the offset for every realization. -/
def LocalOffset (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z t p b m T : X) : Prop :=
  (∃ y j, LocalVia Q e o S K L z t p b y j) ∧
    ∀ y j, LocalVia Q e o S K L z t p b y j →
      ∃ Y, am_mul Q e o b y Y ∧ IntrinsicSum Q T m Y

theorem local_offset (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qp : am_mul Q e o q p b) (rz : Aligned Q e z) (rt : Aligned Q e t)
    (nz : IntrinsicSum Q n z a) (ae : IntrinsicSum Q a e A)
    (mt : IntrinsicSum Q m t c) (ce : IntrinsicSum Q c e B)
    (BA : am_mul Q e o B A J) (nm : IntrinsicSum Q n m N) (tr : IntrinsicSum Q T N J) :
    LocalOffset Q e o S K L z t p b m T := by
  refine ⟨local_path w pin hi eq k' l' hp hq qp rz rt,?_⟩
  intro y j path
  obtain ⟨Y,by',yn⟩ := local_value w pin hi eq k' l' hp hq pn qm qp nz ae mt ce BA path
  obtain ⟨d,tm⟩ := (an_group w).reversible.toProbeSum.total T m
  have dn := defect_assoc w tm (an_swap w nm) tr
  have dy := (an_group w).cancel (an_swap w dn) (an_swap w yn) am_refl
  exact ⟨Y,by',(ag_rows w am_refl am_refl dy).mp tm⟩

/-- A split of the determinant fixes its linear coefficient. -/
theorem split_sum (w : rw_marked Q e o f M D P)
    (sp : SplitAt Q e o n z x u) (nz : IntrinsicSum Q n z a) (ae : IntrinsicSum Q a e A) :
    IntrinsicSum Q x u A := by
  obtain ⟨_,_,_,nz',ae',xu⟩ := sp
  have g := an_group w
  have same := g.single ((ag_rows w (g.single nz' nz) am_refl am_refl).mp ae') ae
  exact (ag_rows w am_refl am_refl same).mp xu

/-- The same trace works for both orders, using each shift on its own
    prime in both orders. Any adjoint splittings satisfy the gap formula. -/
theorem local_diamond (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qp : am_mul Q e o q p b) (rz : Aligned Q e z) (rt : Aligned Q e t) :
    ∃ T, LocalOffset Q e o S K L z t p b m T ∧ LocalOffset Q e o S K L t z q b n T ∧
      ∀ x u y v, SplitAt Q e o n z x u → SplitAt Q e o m t y v →
        am_star Q e o x u → am_star Q e o y v → TraceGap Q e o x u y v T := by
  have g := an_group w
  obtain ⟨a,ra,nz,_⟩ := ah_sum w (norm_aligned w pn) rz
  obtain ⟨c,rc,mt,_⟩ := ah_sum w (norm_aligned w qm) rt
  obtain ⟨A,rA,ae,_⟩ := ah_sum w ra am_unit
  obtain ⟨B,rB,ce,_⟩ := ah_sum w rc am_unit
  obtain ⟨J,AB,_⟩ := am_total w rA B
  obtain ⟨N,nm⟩ := g.reversible.toProbeSum.total n m
  obtain ⟨T,nt⟩ := g.reversible.onto N J
  have tr := an_swap w nt
  have pq := aq_comm w qp (gaussian_axis w hp.1)
  exact ⟨T,local_offset w pin hi eq k' l' hp hq pn qm qp rz rt nz ae mt ce (aq_comm w AB rB) nm tr,
    local_offset w pin hi eq k' l' hq hp qm pn pq rt rz mt ce nz ae AB (an_swap w nm) tr,
    fun _ _ _ _ hx hy sx sy => adjoint_gap w sx sy hx.1 hy.1
      (split_sum w hx nz ae) (split_sum w hy mt ce) AB nm tr⟩

/-- The primes themselves and their adjoints give a concrete witness
    with strictly positive discrepancy. No power function is assumed. -/
theorem local_witness (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ p q n m b z t u v T,
      PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧ NormAt Q e o p n ∧
      NormAt Q e o q m ∧ (¬ SameRow Q n m) ∧ am_mul Q e o q p b ∧
      SplitAt Q e o n z p u ∧ SplitAt Q e o m t q v ∧ am_star Q e o p u ∧ am_star Q e o q v ∧
      LocalOffset Q e o S K L z t p b m T ∧ LocalOffset Q e o S K L t z q b n T ∧
      TraceGap Q e o p u q v T ∧ ¬ SameRow Q p q := by
  obtain ⟨p,q,n,m,hp,hq,pn,qm,ne⟩ := distinct_primes w pin hi
  obtain ⟨u,sp,pu⟩ := id pn
  obtain ⟨v,sq,qv⟩ := id qm
  obtain ⟨z,rz,left,_⟩ := split_shift w pin (am_star_axis w (am_star_rev w sp)) pu
  obtain ⟨t,rt,right,_⟩ := split_shift w pin (am_star_axis w (am_star_rev w sq)) qv
  obtain ⟨b,qp,_⟩ := am_total w (ad_axis w qv) p
  obtain ⟨T,fst,snd,gap⟩ := local_diamond w pin hi eq k' l' hp hq pn qm qp rz rt
  exact ⟨p,q,n,m,b,z,t,u,v,T,hp,hq,pn,qm,ne,qp,left,right,sp,sq,fst,snd,
    gap p u q v left right sp sq,fun same => ne (am_congr w pu qv same (am_star_congr w sp sq same))⟩

#print axioms local_offset
#print axioms split_sum
#print axioms local_diamond
#print axioms local_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
