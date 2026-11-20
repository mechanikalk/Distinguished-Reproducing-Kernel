import Drk.Papers.NoFreeParameters.OctonionicQuadraticReturnRigidity

open Drk.FPL
open OctonionicBoundaryObstruction
open OctonionicQuadraticReturnRigidity
open Filter Topology

-- Kernel return alone remains consistent: identity is an exact return.
example (x y : Horizontal) :
    OctonionicCubicEndpoint.kernel (id x) (id y) =
      OctonionicCubicEndpoint.kernel x y := rfl

-- The other surviving global sign is also a genuine exact return.
example (x y : Horizontal) :
    OctonionicCubicEndpoint.kernel (-x) (-y) =
      OctonionicCubicEndpoint.kernel x y :=
  (exact_return_iff_id_or_neg_id (fun x => -x)).mpr (Or.inr rfl) x y

-- Even the positive square follows from exactness for arbitrary functions;
-- the two signs cannot vary independently between input labels.
example (Q : Horizontal → Horizontal)
    (hK : ∀ x y, OctonionicCubicEndpoint.kernel (Q x) (Q y) =
      OctonionicCubicEndpoint.kernel x y) (x : Horizontal) : Q (Q x) = x := by
  rcases return_eq_id_or_neg_id Q hK with rfl | rfl
  · rfl
  · exact neg_neg x

-- The negative square is a distinct constraint, not hidden in exactness.
example : id (id OctonionicCubicEndpoint.one) ≠ -OctonionicCubicEndpoint.one := by
  intro h
  have hr := congrArg Prod.fst h
  norm_num [OctonionicCubicEndpoint.one] at hr

-- No linearity or finite-matrix hypothesis occurs in the quantified endpoint.
example : ¬ ∃ Q : Horizontal → Horizontal,
    (∀ x y, OctonionicCubicEndpoint.kernel (Q x) (Q y) =
      OctonionicCubicEndpoint.kernel x y) ∧
    (∀ x, Q (Q x) = -x) := by
  rintro ⟨Q, hK, hQ⟩
  exact no_exact_quadratic_return Q hK hQ

-- The same proposal's actual event supplies the kernel premise internally.
example {S : Type*} (ki : S → Horizontal → Horizontal → Horizontal)
    (extra : S → Prop) (Q : S → Horizontal → Horizontal) (next : S → S)
    (D : (proposal ki extra Q next).AdmittedDomain)
    {s t : S} (h : D.Transition s t) :
    Q s = id ∨ Q s = fun x => -x :=
  transition_return_eq_id_or_neg_id ki extra Q next D h

-- The local contradiction needs one nonzero first variation of the SAME
-- exact return, without an identity initial value, linearity or a square.
example (R : ℝ → Horizontal → Horizontal) (x v : Horizontal)
    (hderiv : HasDerivAt (fun t => R t x) v 0) (hv : v ≠ 0) :
    ¬ (∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b,
      OctonionicCubicEndpoint.kernel (R t a) (R t b) =
        OctonionicCubicEndpoint.kernel a b) := by
  intro hreturn
  exact hv (response_zero_of_eventual_kernel_return R hreturn x v hderiv)

-- Actual transition outputs supply exactness internally. The state curve
-- can be arbitrary; it is not assumed to be an exponential or group orbit.
example {S : Type*} (ki : S → Horizontal → Horizontal → Horizontal)
    (extra : S → Prop) (Q : S → Horizontal → Horizontal) (next : S → S)
    (D : (proposal ki extra Q next).AdmittedDomain) (source : ℝ → S)
    (x v : Horizontal) (hderiv : HasDerivAt (fun t => Q (source t) x) v 0)
    (hv : v ≠ 0) :
    ¬ (∀ᶠ t in 𝓝 (0 : ℝ), ∃ target, D.Transition (source t) target) := by
  intro htransition
  exact hv (response_zero_of_transition_family ki extra Q next D source htransition x v hderiv)

-- The negative identity remains legal: its orbit response is zero. In
-- particular the new conjunction does not falsely eliminate this sign alone.
example (x : Horizontal) :
    HasDerivAt (fun _ : ℝ => -x) (0 : Horizontal) 0 :=
  hasDerivAt_const _ _

#print axioms return_eq_real_add_left
#print axioms unit_image_imaginary_zero
#print axioms return_eq_id_or_neg_id
#print axioms exact_return_iff_id_or_neg_id
#print axioms return_eq_id_of_fixed_one
#print axioms eventually_identity_of_kernel_return
#print axioms response_zero_of_eventual_kernel_return
#print axioms response_zero_of_transition_family
#print axioms transition_return_eq_id_or_neg_id
#print axioms unit_image_pure
#print axioms return_eq_left_of_square_at_one
#print axioms no_exact_return_square_at_one
#print axioms no_exact_quadratic_return
#print axioms no_local_kernel_return_square_at_one
#print axioms transition_excludes_quarter_at_one
#print axioms no_branch_of_quarter_at_one
