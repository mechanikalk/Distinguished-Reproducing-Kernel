import Drk.Papers.NoFreeParameters.RealOperatorKernelTransport

/-! Complete real-value controls. The quaternionic calculations test the
specified degree-one evaluator, not a complete reproductive model. -/
noncomputable section
open Drk.FPL RealOperatorKernelTransport QuaternionicEvaluationPair
open QuaternionicGeneratorContraction QuaternionicCompactIsotropy Quaternion

-- Kernel naturality constructs the same arbitrary real value isometry on
-- this faithful evaluation model, with no separate Gram or density premise.
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (A : V ≃ₗᵢ[ℝ] V) (v : V) :
    transport (fun _ : Unit => (1 : V →L[ℝ] V)) (Equiv.refl Unit) (fun _ => A)
      (fun f h => h ())
      (by intro x y w; simp [ContinuousLinearMap.one_def]) v = A v := by
  simpa only [Equiv.refl_apply, ContinuousLinearMap.one_apply] using
    transport_evaluation (fun _ : Unit => (1 : V →L[ℝ] V)) (Equiv.refl Unit)
      (fun _ => A) (fun f h => h ())
      (by intro x y w; simp [ContinuousLinearMap.one_def]) () v

-- The inferred all-content evaluation law immediately supplies BOTH
-- directions of each zero fiber; the value space stays arbitrary real.
example {X H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (E : X → H →L[ℝ] V) (g : X ≃ X) (A : X → V ≃ₗᵢ[ℝ] V)
    (hsep : ∀ f, (∀ x, E x f = 0) → f = 0)
    (hK : ∀ x y v, E (g x) ((E (g y)).adjoint (A y v)) =
      A x (E x ((E y).adjoint v))) (x : X) (f : H) :
    E (g x) (transport E g A hsep hK f) = 0 ↔ E x f = 0 :=
  transport_zero_fiber E g A hsep hK x f

-- A generated finite section transforms with both noncommuting unit
-- factors. Its full second coefficient, rather than its real projection,
-- detects the j action.
example (v : ℍ) :
    quaternionicLift iUnit jUnit (by norm_num [iUnit, Quaternion.normSq_def]) (by norm_num [jUnit, Quaternion.normSq_def])
      ((evaluation 1).adjoint v) = WithLp.toLp 2 ![iUnit*v, jUnit*v] := by
  rw [quaternionic_transport, evaluation_adjoint]
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change jUnit*(star (1 : ℍ)*v) = jUnit*v
    simp

-- The origin quotient sees exactly the first factor; the second factor
-- remains visible on the SAME constructed carrier.
example :
    (∀ f : Carrier, evaluation 0
      (quaternionicLift 1 iUnit (by simp) (by norm_num [iUnit, Quaternion.normSq_def]) f) = evaluation 0 f) ∧
    quaternionicLift 1 iUnit (by simp) (by norm_num [iUnit, Quaternion.normSq_def])
      (WithLp.toLp 2 ![0,1]) ≠ WithLp.toLp 2 ![0,1] := by
  constructor
  · intro f
    rw [quaternionic_transport, origin_evaluation, one_mul]
  · rw [quaternionic_transport]
    exact second_factor_visible.1

-- This actual tangent-reversing element has the required minus sign on
-- every quaternionic value, derived for the kernel-generated operator.
example (q : ℍ) (f : Carrier) :
    evaluation (-q) (quaternionicLift (-1) 1 (by simp) (by simp) f) =
      -evaluation q f := quaternionic_parity q f

-- Omitting the nontrivial value transport breaks the literal kernel law:
-- origin-fixing label isometries do not imply unweighted full kernel return.
example : evaluation (iUnit * ((1/2 : ℝ) • (1 : ℍ)))
      ((evaluation (iUnit * ((1/2 : ℝ) • jUnit))).adjoint 1) ≠
    evaluation ((1/2 : ℝ) • (1 : ℍ)) ((evaluation ((1/2 : ℝ) • jUnit)).adjoint 1) := by
  rw [evaluation_contraction, evaluation_contraction]
  intro h
  have hj := congrArg (fun q : ℍ => q.imJ) h
  norm_num [iUnit, jUnit] at hj

-- The full-valued lifted identity is an actual identity on all content,
-- without any minimal finite carrier assumption in the generic theorem.
example (f : Carrier) : quaternionicLift 1 1 (by simp) (by simp) f = f := by
  rw [quaternionic_transport]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [isotropy]

#print axioms images_gram
#print axioms images_range
#print axioms transport_section
#print axioms transport_evaluation
#print axioms transport_zero_fiber
#print axioms originQuotient_eq
#print axioms quaternionic_transport
#print axioms quaternionic_parity
