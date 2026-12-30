import RHPrime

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

/-- The first prime node, read on both actual tables. Its negative
    gap is one, so L(x,x)=2³ and L(x,x) K(x,x)=3³. -/
theorem first_prime_node (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ a b z, K a b z ↔ ac_compact Q e o a b z)
    (l' : ∀ a b z, L a b z ↔ ac_partner Q e o a b z) :
    ∃ q x n a k l u, IntrinsicSum Q e i q ∧ IntrinsicSum Q e e n ∧
      IntrinsicSum Q n e a ∧ NormAt Q e o q n ∧ PrimeEquation Q e o i q ∧
      Node Q e o f i x e q ∧ hs_pair Q e o false q e q e e ∧
      K x x k ∧ L x x l ∧ hs_cube Q e o n l ∧ hs_cube Q e o a u ∧ am_mul Q e o l k u := by
  obtain ⟨q,n,ei,ee,qn,atom⟩ := first_atom w hi
  obtain ⟨x,_,_,node,_⟩ := inverse_node w hi atom.1 atom.2.1 atom.2.2.1
  have g := an_group w
  obtain ⟨a,ne⟩ := g.reversible.toProbeSum.total n e
  obtain ⟨m,em,_⟩ := g.inverse e
  obtain ⟨b,qb,qd⟩ := qn
  have pos : hs_pair Q e o true q e q e a :=
    ⟨b,n,e,e,qb,qd,ap_scalar w am_unit,am_refl,ne⟩
  have neg : hs_pair Q e o false q e q e e :=
    ⟨b,n,e,m,qb,qd,ap_scalar w am_unit,em,ro_back w ee em⟩
  have hx := node.2.2.1
  have qx := node.2.2.2.1
  obtain ⟨j,u,v,k,l,cj,cu,cv,ck,cl,jk,vl⟩ :=
    node_equations w k' l' hx hx qx qx qb qd pos neg
  obtain ⟨p,ep,ev⟩ := cv
  have pe := am_congr w ep am_one_left am_refl am_refl
  have ve := am_congr w ev am_one_left am_refl pe
  have jl := am_congr w vl am_one_left ve am_refl
  obtain ⟨d,dd,dj⟩ := cj
  exact ⟨q,x,n,a,k,l,u,ei,ee,ne,⟨b,qb,qd⟩,(prime_iff_atom w hi).mpr atom,
    node,neg,ck,cl,⟨d,dd,am_move w dj am_refl am_refl jl⟩,cu,
    am_move w jk jl am_refl am_refl⟩

/-- One lattice on the recovered scalar axis, with exact coordinates
    and no dependence on the orientation of the quarter turn. -/
def LatticeLaws (Q : X → X → Prop) (e o i : X) : Prop :=
  (∀ j, Turn Q e o j → ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o j x) ∧
  Gaussian Q e o i o ∧ Gaussian Q e o i e ∧ Gaussian Q e o i i ∧
  (∀ x y z, Gaussian Q e o i x → Gaussian Q e o i y →
    IntrinsicSum Q x y z → Gaussian Q e o i z) ∧
  (∀ x y, Gaussian Q e o i x → IntrinsicSum Q x y o → Gaussian Q e o i y) ∧
  (∀ x y z, Gaussian Q e o i x → Gaussian Q e o i y →
    am_mul Q e o x y z → Gaussian Q e o i z) ∧
  (∀ x y, Gaussian Q e o i x → am_star Q e o x y → Gaussian Q e o i y) ∧
  (∀ z, Gaussian Q e o i z → ∀ S : X → Prop, S o → S e → S i →
    (∀ x y t, S x → S y → IntrinsicSum Q x y t → S t) →
    (∀ x y, S x → IntrinsicSum Q x y o → S y) → S z) ∧
  (∀ x y u z a b v, Whole Q e o x → Whole Q e o y →
    am_mul Q e o i y u → IntrinsicSum Q x u z → Whole Q e o a → Whole Q e o b →
    am_mul Q e o i b v → IntrinsicSum Q a v z → x=a ∧ y=b) ∧
  (∀ x, Gaussian Q e o i x → ∃ n, NormAt Q e o x n ∧ rc_count Q e o n) ∧
  (∀ x y z a b c, NormAt Q e o x a → NormAt Q e o y b →
    am_mul Q e o x y z → NormAt Q e o z c → am_mul Q e o a b c) ∧
  (∀ x, Gaussian Q e o i x → (LatticeUnit Q e o i x ↔ NormAt Q e o x e)) ∧
  (∀ x, LatticeUnit Q e o i x ↔
     SameRow Q e x ∨ IntrinsicSum Q e x o ∨ SameRow Q i x ∨ IntrinsicSum Q i x o)

theorem lattice_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) : LatticeLaws Q e o i :=
  ⟨fun _ hj _ => ⟨gaussian_change w hi hj,gaussian_change w hj hi⟩,
    gaussian_real w hi (.inl (rc_null am_refl)),gaussian_real w hi (.inl (count_one w)),
    gaussian_turn w hi,fun _ _ _ => gaussian_add w,fun _ _ => gaussian_neg w,
    fun _ _ _ => gaussian_mul w hi,fun _ _ => gaussian_star w hi,
    fun _ => gaussian_span w,fun _ _ _ _ _ _ _ => gaussian_coordinates w pin hi,
    fun _ => gaussian_norm w hi,fun _ _ _ _ _ _ => norm_mul w,
    fun _ => unit_iff_norm w hi,four_units w hi⟩

/-- The denominator projection covers every nonzero lattice element.
    Its prime equation and the first such node are on the same plane. -/
def DenominatorLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) : Prop :=
  (∀ q, Gaussian Q e o i q → (¬ SameRow Q q o) → ∃ x p, Node Q e o f i x p q) ∧
  (∀ x p q r s, Node Q e o f i x p q → Node Q e o f i x r s →
    ∃ u, LatticeUnit Q e o i u ∧ am_mul Q e o u q s ∧ am_mul Q e o u p r) ∧
  (∀ q, PrimeEquation Q e o i q ↔ Atom Q e o i q) ∧
  (∀ x p q r s, Node Q e o f i x p q → Node Q e o f i x r s →
    (PrimeEquation Q e o i q ↔ PrimeEquation Q e o i s)) ∧
  (∃ q x n a k l u, IntrinsicSum Q e i q ∧ IntrinsicSum Q e e n ∧
    IntrinsicSum Q n e a ∧ NormAt Q e o q n ∧ PrimeEquation Q e o i q ∧
    Node Q e o f i x e q ∧ hs_pair Q e o false q e q e e ∧
    K x x k ∧ L x x l ∧ hs_cube Q e o n l ∧ hs_cube Q e o a u ∧ am_mul Q e o l k u)

theorem arithmetic_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ a b z, K a b z ↔ ac_compact Q e o a b z)
    (l' : ∀ a b z, L a b z ↔ ac_partner Q e o a b z) :
    (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
      LatticeLaws Q e o i ∧ DenominatorLaws Q e o f i K L :=
  ⟨turn_exists w,fun _ hi => ⟨lattice_laws w pin hi,fun _ => denominator_total w hi,
    fun _ _ _ _ _ => denominator_class w hi,fun _ => prime_iff_atom w hi,
    fun _ _ _ _ _ => prime_independent w hi,first_prime_node w hi k' l'⟩⟩

#print axioms first_prime_node
#print axioms lattice_laws
#print axioms arithmetic_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
