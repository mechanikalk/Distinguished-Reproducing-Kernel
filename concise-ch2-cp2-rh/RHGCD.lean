import RHDivision
import RHImages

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

/-- A common divisor of a,b constructed in the linear span of a,b.
    Testing that span on any set of multiples gives the gcd property. -/
def CommonGenerator (Q : X → X → Prop) (e o i a b d : X) : Prop :=
  Gaussian Q e o i d ∧ Divides Q e o i d a ∧ Divides Q e o i d b ∧
    ∀ S, LinearSet Q e o i S → S a → S b → S d

/-- The recursive call replaces the second input by a strictly smaller
    remainder. Induction takes place on recovered counts. -/
theorem euclidean_generator (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (ha : Gaussian Q e o i a) (hb : Gaussian Q e o i b) :
    ∃ d, CommonGenerator Q e o i a b d := by
  let Goal (n : X) := ∀ x y, Gaussian Q e o i x → Gaussian Q e o i y →
    NormAt Q e o y n → ∃ d, CommonGenerator Q e o i x y d
  have step : ∀ n, rc_count Q e o n →
      (∀ m, rc_count Q e o m → Smaller Q e o m n → Goal m) → Goal n := by
    intro n hn ih x y hx hy yn
    rcases hs_row_cases w y o with yo|ny
    · have ho := gaussian_real w hi (.inl (rc_null am_refl))
      exact ⟨x,hx,divides_self w hi hx,
        ⟨o,ho,am_move w (am_zero_right w (gaussian_axis w hx)) am_refl am_refl (am_rev yo)⟩,
        fun _ _ sx _ => sx⟩
    obtain ⟨q,p,r,m,hq,yq,pr,hr,rm,hm,lt⟩ := gaussian_division w hi hx hy ny yn hn
    obtain ⟨d,hd,dy,dr,gen⟩ := ih m hm lt y r hy hr rm
    have lin := multiples_linear w hi d
    have dp := lin.2 hq dy (aq_comm w yq (gaussian_axis w hq))
    exact ⟨d,hd,lin.1 dp dr pr,dy,
      fun S closed sx sy => gen S closed sy (linear_remainder w closed sx sy hq yq pr)⟩
  obtain ⟨n,bn,hn⟩ := gaussian_norm w hi hb
  exact count_descent w pin Goal step hn a b ha hb bn

theorem common_greatest (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (gen : CommonGenerator Q e o i a b d) (ca : Divides Q e o i c a)
    (cb : Divides Q e o i c b) : Divides Q e o i c d :=
  gen.2.2.2 _ (multiples_linear w hi c) ca cb

/-- The Euclidean alternative for an irreducible q. Either q divides x,
    or q and x generate the unit in every linear set containing them. -/
theorem prime_alternative (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (prime : PrimeEquation Q e o i q) (hx : Gaussian Q e o i x) :
    Divides Q e o i q x ∨ ∀ S, LinearSet Q e o i S → S q → S x → S e := by
  obtain ⟨d,hd,⟨u,hu,du⟩,dx,gen⟩ := euclidean_generator w pin hi prime.1 hx
  rcases ((prime_iff_atom w hi).mp prime).2.2.2 d u hd hu du with unit|unit
  · obtain ⟨_,v,hv,dv⟩ := unit
    exact .inr (fun S lin sq sx => lin.2 hv (gen S lin sq sx) (am_reverse w dv))
  have nd := fun h => prime.2.1 ((am_zero w du).mpr (.inl h))
  exact .inl (divides_trans w hi ((reverse_factor w nd hu du).mpr unit) dx)

theorem generator_cancel (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (gen : ∀ S, LinearSet Q e o i S → S q → S x → S e)
    (hy : Gaussian Q e o i y) (xy : am_mul Q e o x y z)
    (qz : Divides Q e o i q z) : Divides Q e o i q y := by
  have ry := gaussian_axis w hy
  obtain ⟨p,yq,_⟩ := am_total w ry q
  obtain ⟨_,_,prod⟩ := id qz
  have qp : Divides Q e o i q p := ⟨y,hy,aq_comm w yq (ad_axis w prod)⟩
  obtain ⟨v,ye,qv⟩ := gen _ (linear_pull w (multiples_linear w hi q) ry)
    ⟨p,yq,qp⟩ ⟨z,aq_comm w xy ry,qz⟩
  obtain ⟨u,hu,qu⟩ := qv
  exact ⟨u,hu,am_move w qu am_refl am_refl
    (am_congr w ye (am_one_right w ry) am_refl am_refl)⟩

/-- Euclid's lemma for the prime equation selected by the contact images. -/
theorem prime_divides_product (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (prime : PrimeEquation Q e o i q)
    (hx : Gaussian Q e o i x) (hy : Gaussian Q e o i y) (xy : am_mul Q e o x y z)
    (qz : Divides Q e o i q z) : Divides Q e o i q x ∨ Divides Q e o i q y := by
  rcases prime_alternative w pin hi prime hx with qx|gen
  · exact .inl qx
  exact .inr (generator_cancel w hi gen hy xy qz)

/-- Recover the original equation from the product test. -/
theorem prime_product_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) :
    PrimeEquation Q e o i q ↔
      Gaussian Q e o i q ∧ (¬ SameRow Q q o) ∧ (¬ LatticeUnit Q e o i q) ∧
      ∀ x y z, Gaussian Q e o i x → Gaussian Q e o i y → am_mul Q e o x y z →
        Divides Q e o i q z → Divides Q e o i q x ∨ Divides Q e o i q y := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,((prime_iff_atom w hi).mp h).2.2.1,
      fun _ _ _ => prime_divides_product w pin hi h⟩
  rintro ⟨hq,nq,nu,split⟩
  apply (prime_iff_atom w hi).mpr
  refine ⟨hq,nq,nu,?_⟩
  intro x y hx hy xy
  rcases split x y q hx hy xy (divides_self w hi hq) with qx|qy
  · have nx := fun h => nq ((am_zero w xy).mpr (.inl h))
    exact .inr ((reverse_factor w nx hy xy).mp qx)
  have ny := fun h => nq ((am_zero w xy).mpr (.inr h))
  exact .inl ((reverse_factor w ny hx (aq_comm w xy (gaussian_axis w hy))).mp qy)

#print axioms euclidean_generator
#print axioms common_greatest
#print axioms prime_alternative
#print axioms generator_cancel
#print axioms prime_divides_product
#print axioms prime_product_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
