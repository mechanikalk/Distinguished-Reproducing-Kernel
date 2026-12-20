import RHGCD

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b i q x y z : X}

/-- Strong induction on counts. If a smaller count has the predecessor's
    row, use the induction hypothesis on every row below it. The predicate
    itself need not be invariant under renaming. -/
theorem row_count_descent (w : rw_marked Q e o f M D P)
    (S : X → Prop) (step : ∀ x, rc_count Q e o x →
      (∀ y, rc_count Q e o y → Smaller Q e o y x → S y) → S x)
    (hx : rc_count Q e o x) : S x := by
  apply step x hx
  refine rc_induct hx (fun n => ∀ y, rc_count Q e o y → Smaller Q e o y n → S y) ?_ ?_
  · rintro n no y hy ⟨v,hv,nv,yv⟩
    have sum := (ag_rows w am_refl am_refl no).mp yv
    exact (nv (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hv) sum).2).elim
  rintro a b _ ih ab y hy ⟨v,hv,nv,yv⟩
  obtain ⟨c,hc,cv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨t,yc⟩ := (an_group w).reversible.toProbeSum.total y c
  have ta := rc_injective w ((rc_add_step w cv yc).mp yv) ab am_refl
  have ya := (ag_rows w am_refl am_refl ta).mp yc
  rcases rc_cases hc with co|⟨d,hd,dc⟩
  · have same : SameRow Q y a := (rc_add_zero w co).mp ya
    apply step y hy
    rintro z hz ⟨u,hu,nu,zu⟩
    exact ih z hz ⟨u,hu,nu,(ag_rows w am_refl am_refl same).mp zu⟩
  refine ih y hy ⟨c,hc,?_,ya⟩
  intro co
  have sum := (ag_rows w am_refl am_refl co).mp dc
  exact am_one_live w (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w (count_one w)) sum).2

/-- The recursive call replaces the second input by a strictly smaller
    remainder. Induction takes place on recovered counts. -/
theorem row_euclidean_generator (w : rw_marked Q e o f M D P)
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
  exact row_count_descent w Goal step hn a b ha hb bn

/-- The Euclidean alternative for an irreducible q. Either q divides x,
    or q and x generate the unit in every linear set containing them. -/
theorem row_prime_alternative (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : PrimeEquation Q e o i q) (hx : Gaussian Q e o i x) :
    Divides Q e o i q x ∨ ∀ S, LinearSet Q e o i S → S q → S x → S e := by
  obtain ⟨d,hd,⟨u,hu,du⟩,dx,gen⟩ := row_euclidean_generator w hi prime.1 hx
  rcases ((prime_iff_atom w hi).mp prime).2.2.2 d u hd hu du with unit|unit
  · obtain ⟨_,v,hv,dv⟩ := unit
    exact .inr (fun S lin sq sx => lin.2 hv (gen S lin sq sx) (am_reverse w dv))
  have nd := fun h => prime.2.1 ((am_zero w du).mpr (.inl h))
  exact .inl (divides_trans w hi ((reverse_factor w nd hu du).mpr unit) dx)

/-- Euclid's lemma for the prime equation selected by the contact images. -/
theorem row_prime_divides_product (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : PrimeEquation Q e o i q)
    (hx : Gaussian Q e o i x) (hy : Gaussian Q e o i y) (xy : am_mul Q e o x y z)
    (qz : Divides Q e o i q z) : Divides Q e o i q x ∨ Divides Q e o i q y := by
  rcases row_prime_alternative w hi prime hx with qx|gen
  · exact .inl qx
  exact .inr (generator_cancel w hi gen hy xy qz)

/-- Recover the original equation from the product test. -/
theorem row_prime_product_iff (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) :
    PrimeEquation Q e o i q ↔
      Gaussian Q e o i q ∧ (¬ SameRow Q q o) ∧ (¬ LatticeUnit Q e o i q) ∧
      ∀ x y z, Gaussian Q e o i x → Gaussian Q e o i y → am_mul Q e o x y z →
        Divides Q e o i q z → Divides Q e o i q x ∨ Divides Q e o i q y := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,((prime_iff_atom w hi).mp h).2.2.1,
      fun _ _ _ => row_prime_divides_product w hi h⟩
  rintro ⟨hq,nq,nu,split⟩
  apply (prime_iff_atom w hi).mpr
  refine ⟨hq,nq,nu,?_⟩
  intro x y hx hy xy
  rcases split x y q hx hy xy (divides_self w hi hq) with qx|qy
  · have nx := fun h => nq ((am_zero w xy).mpr (.inl h))
    exact .inr ((reverse_factor w nx hy xy).mp qx)
  have ny := fun h => nq ((am_zero w xy).mpr (.inr h))
  exact .inl ((reverse_factor w ny hx (aq_comm w xy (gaussian_axis w hy))).mp qy)

#print axioms row_count_descent
#print axioms row_euclidean_generator
#print axioms row_prime_alternative
#print axioms row_prime_divides_product
#print axioms row_prime_product_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
