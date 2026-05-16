import Drk.Upstream.Geometry.BergmanKernel

/-!
# Kähler Potentials

This file introduces a lightweight upstream-candidate wrapper for Kähler
potentials. The differential-geometric metric construction is intentionally left
for a later layer; this file records the reusable bridge from Bergman kernels to
their logarithmic potentials.
-/

namespace Drk
namespace Upstream

universe u

/-- A Kähler potential on a space `Ω`, represented at this stage as a real-valued function. -/
structure KahlerPotential (Ω : Type u) where
  toFun : Ω -> ℝ

instance {Ω : Type u} : CoeFun (KahlerPotential Ω) (fun _ => Ω -> ℝ) where
  coe φ := φ.toFun

namespace KahlerPotential

@[ext]
theorem ext {Ω : Type u} {φ ψ : KahlerPotential Ω} (h : ∀ z, φ z = ψ z) : φ = ψ := by
  cases φ
  cases ψ
  congr
  funext z
  exact h z

/-- The zero Kähler potential. -/
protected def zero {Ω : Type u} : KahlerPotential Ω where
  toFun _ := 0

instance {Ω : Type u} : Zero (KahlerPotential Ω) where
  zero := KahlerPotential.zero

@[simp]
theorem zero_apply {Ω : Type u} (z : Ω) :
    (0 : KahlerPotential Ω) z = 0 :=
  rfl

/-- A Kähler potential normalized to vanish at a distinguished point. -/
def NormalizedAt {Ω : Type u} (φ : KahlerPotential Ω) (basePoint : Ω) : Prop :=
  φ basePoint = 0

theorem zero_normalizedAt {Ω : Type u} (basePoint : Ω) :
    (0 : KahlerPotential Ω).NormalizedAt basePoint :=
  rfl

/-- Add a real constant to a Kähler potential. Kähler metrics are usually insensitive to this
operation; the metric-level statement belongs in a later differential-geometric layer. -/
def addConst {Ω : Type u} (φ : KahlerPotential Ω) (c : ℝ) : KahlerPotential Ω where
  toFun z := φ z + c

@[simp]
theorem addConst_apply {Ω : Type u} (φ : KahlerPotential Ω) (c : ℝ) (z : Ω) :
    φ.addConst c z = φ z + c :=
  rfl

theorem addConst_normalized_value {Ω : Type u} {φ : KahlerPotential Ω} {basePoint : Ω}
    (h : φ.NormalizedAt basePoint) (c : ℝ) :
    φ.addConst c basePoint = c := by
  simp [addConst, NormalizedAt] at h ⊢
  exact h

/-- Pull back a Kähler potential along a function. -/
def pullback {Ω Ω' : Type u} (φ : KahlerPotential Ω) (f : Ω' -> Ω) :
    KahlerPotential Ω' where
  toFun z := φ (f z)

@[simp]
theorem pullback_apply {Ω Ω' : Type u} (φ : KahlerPotential Ω) (f : Ω' -> Ω) (z : Ω') :
    φ.pullback f z = φ (f z) :=
  rfl

theorem pullback_normalizedAt {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    {f : Ω' -> Ω} {basePoint : Ω'} (h : φ.NormalizedAt (f basePoint)) :
    (φ.pullback f).NormalizedAt basePoint :=
  h

/-- The Kähler potential induced by a Bergman kernel: `z ↦ log K(z,z)`. -/
noncomputable def fromBergmanKernel {Ω : Type u} (K : BergmanKernel Ω) : KahlerPotential Ω where
  toFun := K.potential

@[simp]
theorem fromBergmanKernel_apply {Ω : Type u} (K : BergmanKernel Ω) (z : Ω) :
    fromBergmanKernel K z = K.potential z :=
  rfl

theorem fromBergmanKernel_normalizedAt {Ω : Type u} {K : BergmanKernel Ω} {basePoint : Ω}
    (h : K.NormalizedAt basePoint) :
    (fromBergmanKernel K).NormalizedAt basePoint := by
  exact BergmanKernel.potential_eq_zero_of_normalizedAt h

@[simp]
theorem fromBergmanKernel_one {Ω : Type u} :
    fromBergmanKernel (1 : BergmanKernel Ω) = 0 := by
  ext z
  exact BergmanKernel.one_potential z

theorem fromBergmanKernel_pullback {Ω Ω' : Type u} (K : BergmanKernel Ω) (f : Ω' -> Ω)
    (hdiag : (K.toHermitianKernel.pullback f).HasStrictlyPositiveDiagonal) :
    fromBergmanKernel (K.pullback f hdiag) = (fromBergmanKernel K).pullback f := by
  ext z
  rfl

/-- Positive scalar multiplication of a Bergman kernel adds the logarithm of
the scalar to the induced Kähler potential. -/
theorem fromBergmanKernel_nnrealSMul {Ω : Type u} (r : NNReal)
    (K : BergmanKernel Ω) (hr : 0 < r) :
    fromBergmanKernel (K.nnrealSMul r hr) =
      (fromBergmanKernel K).addConst (Real.log (r : ℝ)) := by
  ext z
  simp [fromBergmanKernel, BergmanKernel.potential,
    addConst]
  rw [Real.log_mul]
  · ring
  · exact ne_of_gt (by exact_mod_cast hr : 0 < (r : ℝ))
  · exact ne_of_gt (K.diagonalReal_pos z)

/-- Two Kähler potentials differing by an additive constant. This is the function-level
equivalence relation that later metric constructions should quotient by or prove invariant under. -/
def DiffersByConstant {Ω : Type u} (φ ψ : KahlerPotential Ω) : Prop :=
  ∃ c : ℝ, ∀ z, ψ z = φ z + c

theorem differsByConstant_refl {Ω : Type u} (φ : KahlerPotential Ω) :
    φ.DiffersByConstant φ := by
  refine ⟨0, ?_⟩
  intro z
  simp

/-- Differing by a constant is symmetric. -/
theorem differsByConstant_symm {Ω : Type u} {φ ψ : KahlerPotential Ω}
    (h : φ.DiffersByConstant ψ) : ψ.DiffersByConstant φ := by
  rcases h with ⟨c, hc⟩
  refine ⟨-c, ?_⟩
  intro z
  have hz := hc z
  linarith

/-- Differing by a constant is transitive. -/
theorem differsByConstant_trans {Ω : Type u} {φ ψ χ : KahlerPotential Ω}
    (hφψ : φ.DiffersByConstant ψ) (hψχ : ψ.DiffersByConstant χ) :
    φ.DiffersByConstant χ := by
  rcases hφψ with ⟨c, hc⟩
  rcases hψχ with ⟨d, hd⟩
  refine ⟨c + d, ?_⟩
  intro z
  rw [hd z, hc z]
  ring

/-- Adding a constant produces a potential differing by a constant. -/
theorem differsByConstant_addConst {Ω : Type u} (φ : KahlerPotential Ω) (c : ℝ) :
    φ.DiffersByConstant (φ.addConst c) := by
  refine ⟨c, ?_⟩
  intro z
  rfl

/-- Pullback preserves the relation of differing by a constant. -/
theorem differsByConstant_pullback {Ω Ω' : Type u}
    {φ ψ : KahlerPotential Ω} (h : φ.DiffersByConstant ψ)
    (f : Ω' -> Ω) :
    (φ.pullback f).DiffersByConstant (ψ.pullback f) := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro z
  exact hc (f z)

/-- Positive scalar multiplication of a Bergman kernel does not change its
induced Kähler potential except by an additive constant. -/
theorem fromBergmanKernel_nnrealSMul_differsByConstant {Ω : Type u}
    (r : NNReal) (K : BergmanKernel Ω) (hr : 0 < r) :
    (fromBergmanKernel K).DiffersByConstant
      (fromBergmanKernel (K.nnrealSMul r hr)) := by
  rw [fromBergmanKernel_nnrealSMul]
  exact differsByConstant_addConst (fromBergmanKernel K) (Real.log (r : ℝ))

/-- A lightweight metric-tensor carrier on a space `Ω`.

The tangent fibers are kept abstract until a manifold model is selected. This is
enough to make induced-metric hypotheses carry actual metric data rather than a
vacuous proposition. -/
structure MetricTensorData (Ω : Type u) where
  Tangent : Ω -> Type u
  metric : ∀ z, Tangent z -> Tangent z -> ℝ
  symmetric : ∀ z v w, metric z v w = metric z w v

namespace MetricTensorData

variable {Ω : Type u} (g : MetricTensorData Ω)

/-- The tangent fiber used by a lightweight metric tensor. -/
def tangent (z : Ω) : Type u :=
  g.Tangent z

/-- Evaluate the metric tensor at a point. -/
def eval {z : Ω} (v w : g.tangent z) : ℝ :=
  g.metric z v w

/-- The lightweight metric tensor is symmetric in its two tangent arguments. -/
theorem eval_comm {z : Ω} (v w : g.tangent z) :
    g.eval v w = g.eval w v :=
  g.symmetric z v w

/-- Pull back a lightweight metric tensor along a map of underlying spaces. -/
def pullback {Ω Ω' : Type u} (g : MetricTensorData Ω) (f : Ω' -> Ω) :
    MetricTensorData Ω' where
  Tangent z := g.Tangent (f z)
  metric z v w := g.metric (f z) v w
  symmetric z v w := g.symmetric (f z) v w

@[simp]
theorem pullback_tangent {Ω Ω' : Type u} (g : MetricTensorData Ω)
    (f : Ω' -> Ω) (z : Ω') :
    (g.pullback f).tangent z = g.tangent (f z) :=
  rfl

@[simp]
theorem pullback_eval {Ω Ω' : Type u} (g : MetricTensorData Ω)
    (f : Ω' -> Ω) {z : Ω'} (v w : (g.pullback f).tangent z) :
    (g.pullback f).eval v w = g.eval v w :=
  rfl

end MetricTensorData

/-- Data witnessing that a Kähler potential has an induced metric-level object.

This deliberately avoids choosing the eventual mathlib manifold/Hessian API, but
it is not vacuous: a caller must provide a concrete metric-tensor carrier. -/
structure InducedMetricData {Ω : Type u} (_φ : KahlerPotential Ω) where
  metricTensor : MetricTensorData Ω

namespace InducedMetricData

variable {Ω : Type u} {φ : KahlerPotential Ω} (M : InducedMetricData φ)

/-- The tangent fiber supplied by induced-metric data. -/
def tangent (z : Ω) : Type u :=
  M.metricTensor.tangent z

/-- The metric value supplied by induced-metric data. -/
def metricAt {z : Ω} (v w : M.tangent z) : ℝ :=
  M.metricTensor.eval v w

/-- The induced metric data includes symmetry of the metric form. -/
theorem metricAt_comm {z : Ω} (v w : M.tangent z) :
    M.metricAt v w = M.metricAt w v :=
  M.metricTensor.eval_comm v w

/-- Reinterpret induced metric data for another potential on the same space,
retaining the same lightweight metric tensor.  This is the data-level carrier
behind invariance under adding constants to a Kähler potential. -/
def forPotential (ψ : KahlerPotential Ω) : InducedMetricData ψ where
  metricTensor := M.metricTensor

@[simp]
theorem forPotential_metricTensor (ψ : KahlerPotential Ω) :
    (M.forPotential ψ).metricTensor = M.metricTensor :=
  rfl

/-- If two potentials differ by a constant, the same concrete metric tensor
serves as induced-metric data for the second potential. -/
def ofDiffersByConstant {ψ : KahlerPotential Ω}
    (_h : φ.DiffersByConstant ψ) : InducedMetricData ψ :=
  M.forPotential ψ

@[simp]
theorem ofDiffersByConstant_metricTensor {ψ : KahlerPotential Ω}
    (h : φ.DiffersByConstant ψ) :
    (M.ofDiffersByConstant h).metricTensor = M.metricTensor :=
  rfl

/-- Adding a constant to a Kähler potential preserves the same concrete
induced metric tensor. -/
def addConst (c : ℝ) : InducedMetricData (φ.addConst c) :=
  M.ofDiffersByConstant (KahlerPotential.differsByConstant_addConst φ c)

@[simp]
theorem addConst_metricTensor (c : ℝ) :
    (M.addConst c).metricTensor = M.metricTensor :=
  rfl

@[simp]
theorem addConst_tangent (c : ℝ) (z : Ω) :
    (M.addConst c).tangent z = M.tangent z :=
  rfl

@[simp]
theorem addConst_metricAt (c : ℝ) {z : Ω}
    (v w : (M.addConst c).tangent z) :
    (M.addConst c).metricAt v w = M.metricAt v w :=
  rfl

/-- Pull back induced metric data along a map of underlying spaces. -/
def pullback {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    (M : InducedMetricData φ) (f : Ω' -> Ω) :
    InducedMetricData (φ.pullback f) where
  metricTensor := M.metricTensor.pullback f

@[simp]
theorem pullback_metricTensor {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    (M : InducedMetricData φ) (f : Ω' -> Ω) :
    (M.pullback f).metricTensor = M.metricTensor.pullback f :=
  rfl

/-- Pullback induced-metric data uses the pulled-back tangent fiber. -/
@[simp]
theorem pullback_tangent {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    (M : InducedMetricData φ) (f : Ω' -> Ω) (z : Ω') :
    (M.pullback f).tangent z = M.tangent (f z) :=
  rfl

/-- Pullback induced-metric data evaluates by the original metric tensor at
the image point. -/
@[simp]
theorem pullback_metricAt {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    (M : InducedMetricData φ) (f : Ω' -> Ω) {z : Ω'}
    (v w : (M.pullback f).tangent z) :
    (M.pullback f).metricAt v w = M.metricAt v w :=
  rfl

end InducedMetricData

/-- A Kähler potential induces a metric when it carries metric-level witness
data. -/
def InducesMetric {Ω : Type u} (φ : KahlerPotential Ω) : Prop :=
  Nonempty (InducedMetricData φ)

namespace InducedMetricData

variable {Ω : Type u} {φ : KahlerPotential Ω}

/-- Build induced-metric data for a potential from a concrete lightweight
metric tensor. -/
def ofMetricTensor {Ω : Type u} (φ : KahlerPotential Ω)
    (metricTensor : MetricTensorData Ω) : InducedMetricData φ where
  metricTensor := metricTensor

/-- The induced-metric constructor retains the supplied metric tensor
definitionally. -/
@[simp]
theorem ofMetricTensor_metricTensor {Ω : Type u}
    (φ : KahlerPotential Ω) (metricTensor : MetricTensorData Ω) :
    (ofMetricTensor φ metricTensor).metricTensor = metricTensor :=
  rfl

/-- Promote concrete induced-metric data to the proposition-level wrapper. -/
theorem toInducesMetric (M : InducedMetricData φ) : φ.InducesMetric :=
  ⟨M⟩

/-- Constant-shift transport of concrete induced-metric data promotes to the
proposition-level wrapper. -/
theorem ofDiffersByConstant_toInducesMetric {ψ : KahlerPotential Ω}
    (M : InducedMetricData φ) (h : φ.DiffersByConstant ψ) :
    ψ.InducesMetric :=
  (M.ofDiffersByConstant h).toInducesMetric

/-- Pullback transport of concrete induced-metric data promotes to the
proposition-level wrapper. -/
theorem pullback_toInducesMetric {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    (M : InducedMetricData φ) (f : Ω' -> Ω) :
    (φ.pullback f).InducesMetric :=
  (M.pullback f).toInducesMetric

/-- A concrete lightweight metric tensor supplies the proposition-level
induced-metric wrapper. -/
theorem ofMetricTensor_toInducesMetric {Ω : Type u}
    (φ : KahlerPotential Ω) (metricTensor : MetricTensorData Ω) :
    φ.InducesMetric :=
  (ofMetricTensor φ metricTensor).toInducesMetric

end InducedMetricData

namespace InducesMetric

variable {Ω : Type u} {φ : KahlerPotential Ω}

/-- Extract induced-metric data from the proposition wrapper. -/
noncomputable def data (h : φ.InducesMetric) : InducedMetricData φ :=
  Classical.choice h

/-- The metric tensor attached to an induced-metric witness. -/
noncomputable def metricTensor (h : φ.InducesMetric) : MetricTensorData Ω :=
  h.data.metricTensor

/-- The induced-metric witness supplies symmetric metric values. -/
theorem metricTensor_symmetric (h : φ.InducesMetric) (z : Ω)
    (v w : (h.metricTensor).tangent z) :
    (h.metricTensor).eval v w = (h.metricTensor).eval w v :=
  (h.metricTensor).eval_comm v w

/-- Data-level constant-shift transport from an induced-metric proposition:
use this when subsequent arguments need the concrete metric tensor rather than
only the proposition wrapper. -/
noncomputable def addConstData (h : φ.InducesMetric) (c : ℝ) :
    InducedMetricData (φ.addConst c) :=
  h.data.addConst c

@[simp]
theorem addConstData_metricTensor (h : φ.InducesMetric) (c : ℝ) :
    (h.addConstData c).metricTensor = h.metricTensor :=
  rfl

/-- The data-level constant-shift transport projects back to the
proposition-level induced-metric wrapper. -/
theorem addConstData_toInducesMetric (h : φ.InducesMetric) (c : ℝ) :
    (φ.addConst c).InducesMetric :=
  (h.addConstData c).toInducesMetric

/-- Adding a constant to a Kähler potential preserves existence of induced
metric data. -/
theorem addConst (h : φ.InducesMetric) (c : ℝ) :
    (φ.addConst c).InducesMetric :=
  h.addConstData_toInducesMetric c

/-- Data-level constant-difference transport from an induced-metric
proposition. -/
noncomputable def ofDiffersByConstantData {ψ : KahlerPotential Ω}
    (h : φ.InducesMetric) (hconst : φ.DiffersByConstant ψ) :
    InducedMetricData ψ :=
  h.data.ofDiffersByConstant hconst

@[simp]
theorem ofDiffersByConstantData_metricTensor {ψ : KahlerPotential Ω}
    (h : φ.InducesMetric) (hconst : φ.DiffersByConstant ψ) :
    (h.ofDiffersByConstantData hconst).metricTensor = h.metricTensor :=
  rfl

/-- The data-level constant-difference transport projects back to the
proposition-level induced-metric wrapper. -/
theorem ofDiffersByConstantData_toInducesMetric {ψ : KahlerPotential Ω}
    (h : φ.InducesMetric) (hconst : φ.DiffersByConstant ψ) :
    ψ.InducesMetric :=
  (h.ofDiffersByConstantData hconst).toInducesMetric

/-- Any potential differing by a constant from one with induced metric data
also has induced metric data. -/
theorem ofDiffersByConstant {ψ : KahlerPotential Ω}
    (h : φ.InducesMetric) (hconst : φ.DiffersByConstant ψ) :
    ψ.InducesMetric :=
  h.ofDiffersByConstantData_toInducesMetric hconst

/-- Data-level pullback transport from an induced-metric proposition. -/
noncomputable def pullbackData {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    (h : φ.InducesMetric) (f : Ω' -> Ω) :
    InducedMetricData (φ.pullback f) :=
  h.data.pullback f

@[simp]
theorem pullbackData_metricTensor {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    (h : φ.InducesMetric) (f : Ω' -> Ω) :
    (h.pullbackData f).metricTensor = h.metricTensor.pullback f :=
  rfl

/-- The data-level pullback transport projects back to the proposition-level
induced-metric wrapper. -/
theorem pullbackData_toInducesMetric {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    (h : φ.InducesMetric) (f : Ω' -> Ω) :
    (φ.pullback f).InducesMetric :=
  (h.pullbackData f).toInducesMetric

/-- Pullback preserves existence of induced metric data. -/
theorem pullback {Ω Ω' : Type u} {φ : KahlerPotential Ω}
    (h : φ.InducesMetric) (f : Ω' -> Ω) :
    (φ.pullback f).InducesMetric :=
  h.pullbackData_toInducesMetric f

end InducesMetric

end KahlerPotential

end Upstream
end Drk
