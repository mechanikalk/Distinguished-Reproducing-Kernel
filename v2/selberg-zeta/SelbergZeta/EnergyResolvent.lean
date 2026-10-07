import SelbergZeta.UnboundedResolvent

/-!
Variational resolvent construction from a Hilbert energy space. If `j : V → H`
is its continuous inclusion, the Riesz solution operator is `j.adjoint` and the
resolvent on `H` is `j ∘ j.adjoint`. Dense range makes the resolvent injective;
compactness of the inclusion makes it compact. The weak equation characterizes
the domain and action of the resulting self-adjoint operator.

For a quotient Laplacian, `V` must still be constructed from the hyperbolic
Dirichlet energy and its inclusion proved compact. These are not hypotheses
silently hidden in a structure called a Laplacian.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace

namespace SelbergZeta

universe u v

variable {V : Type v} {H : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def energyResolvent (j : V →L[ℂ] H) : H →L[ℂ] H := j ∘L j.adjoint

theorem energyResolvent_symmetric (j : V →L[ℂ] H) : (energyResolvent j).IsSymmetric := by
  intro x y
  change inner ℂ (j (j.adjoint x)) y = inner ℂ x (j (j.adjoint y))
  rw [← j.adjoint_inner_right, j.adjoint_inner_left]

theorem energyResolvent_injective (j : V →L[ℂ] H) (hd : DenseRange j) :
    Function.Injective (energyResolvent j) := by
  apply LinearMap.ker_eq_bot.mp
  change (j ∘L j.adjoint).ker = ⊥
  rw [ContinuousLinearMap.ker_self_comp_adjoint, ← ContinuousLinearMap.orthogonal_range,
    ← Submodule.topologicalClosure_eq_top_iff,
    ← Submodule.dense_iff_topologicalClosure_eq_top]
  exact hd

theorem energyResolvent_compact (j : V →L[ℂ] H) (hc : IsCompactOperator j) :
    IsCompactOperator (energyResolvent j) := hc.comp_clm j.adjoint

/-- The Riesz representative solves the energy equation for every test vector. -/
theorem energyResolvent_weak_solution (j : V →L[ℂ] H) (f : H) (v : V) :
    inner ℂ (j.adjoint f) v = inner ℂ f (j v) := j.adjoint_inner_left v f

/-- The weak energy equation determines its solution uniquely. -/
theorem energyResolvent_weak_unique (j : V →L[ℂ] H) (f : H) (u : V)
    (hu : ∀ v : V, inner ℂ u v = inner ℂ f (j v)) : u = j.adjoint f := by
  apply ext_inner_right ℂ
  intro v
  rw [j.adjoint_inner_left, hu]

def energyOperator (j : V →L[ℂ] H) (hd : DenseRange j) (a : ℝ) : H →ₗ.[ℂ] H :=
  resolventOperator (energyResolvent j) (energyResolvent_injective j hd) a

theorem energyOperator_selfAdjoint (j : V →L[ℂ] H) (hd : DenseRange j) (a : ℝ) :
    IsSelfAdjoint (energyOperator j hd a) :=
  resolventOperator_selfAdjoint _ _ (energyResolvent_symmetric j) a

/-- Domain membership and the operator value are equivalent to the weak equation.
The norm on `V` encodes the shifted energy form. -/
theorem energyOperator_graph_iff (j : V →L[ℂ] H) (hd : DenseRange j) (a : ℝ)
    (x f : H) :
    (∃ hx : x ∈ (energyOperator j hd a).domain,
      energyOperator j hd a ⟨x, hx⟩ = f) ↔
    ∃ u : V, j u = x ∧
      ∀ v : V, inner ℂ u v = inner ℂ (f + (a : ℂ) • x) (j v) := by
  constructor
  · rintro ⟨hx, hf⟩
    refine ⟨j.adjoint (f + (a : ℂ) • x), ?_, fun v ↦ j.adjoint_inner_left v _⟩
    have hi := resolventOperator_right_inverse (energyResolvent j)
      (energyResolvent_injective j hd) a ⟨x, hx⟩
    change energyResolvent j (energyOperator j hd a ⟨x, hx⟩ + (a : ℂ) • x) = x at hi
    rw [hf] at hi
    exact hi
  · rintro ⟨u, hu, hw⟩
    have he := energyResolvent_weak_unique j (f + (a : ℂ) • x) u hw
    have hr : energyResolvent j (f + (a : ℂ) • x) = x := by
      change j (j.adjoint (f + (a : ℂ) • x)) = x
      rw [← he, hu]
    refine ⟨⟨f + (a : ℂ) • x, hr⟩, ?_⟩
    have hi := resolventOperator_apply_of_eq (energyResolvent j)
      (energyResolvent_injective j hd) a x (f + (a : ℂ) • x) hr
    simpa only [energyOperator, add_sub_cancel_right] using hi

/-- A contractive inclusion gives a nonnegative operator after shifting by one. -/
theorem energyOperator_nonnegative (j : V →L[ℂ] H) (hd : DenseRange j)
    (hj : ∀ v : V, ‖j v‖ ≤ ‖v‖) (x : (energyOperator j hd 1).domain) :
    0 ≤ (inner ℂ (energyOperator j hd 1 x) (x : H)).re := by
  obtain ⟨u, hu, hw⟩ := (energyOperator_graph_iff j hd 1 x
    (energyOperator j hd 1 x)).mp ⟨x.property, rfl⟩
  have he := congrArg Complex.re (hw u)
  simp only [hu, Complex.ofReal_one, one_smul, inner_add_left,
    Complex.add_re] at he
  change RCLike.re (inner ℂ u u) =
    (inner ℂ (energyOperator j hd 1 x) (x : H)).re +
      RCLike.re (inner ℂ (x : H) (x : H)) at he
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at he
  have hn := hj u
  rw [hu] at hn
  nlinarith [norm_nonneg u, norm_nonneg (x : H)]

/-- Compactness of the energy inclusion supplies a nonnegative discrete
variational spectrum. No eigenbasis is included among the assumptions. -/
theorem energyOperator_eigenbasis (j : V →L[ℂ] H) (hd : DenseRange j)
    (hc : IsCompactOperator j) (hj : ∀ v : V, ‖j v‖ ≤ ‖v‖) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (eigenvalue : ι → ℝ),
      (∀ i, 0 ≤ eigenvalue i) ∧
      ∀ i, ∃ hi : b i ∈ (energyOperator j hd 1).domain,
        energyOperator j hd 1 ⟨b i, hi⟩ = (eigenvalue i : ℂ) • b i := by
  obtain ⟨ι, b, μ, _, _, he⟩ := resolventOperator_eigenbasis (energyResolvent j)
    (energyResolvent_injective j hd) (energyResolvent_symmetric j)
    (energyResolvent_compact j hc) 1
  have he' (i : ι) : ∃ hi : b i ∈ (energyOperator j hd 1).domain,
      energyOperator j hd 1 ⟨b i, hi⟩ = (((μ i)⁻¹ - 1 : ℝ) : ℂ) • b i := by
    simpa only [energyOperator, Complex.real_smul] using he i
  refine ⟨ι, b, fun i ↦ (μ i)⁻¹ - 1, ?_, he'⟩
  intro i
  obtain ⟨hi, heig⟩ := he' i
  have hn := energyOperator_nonnegative j hd hj ⟨b i, hi⟩
  rw [heig, inner_smul_left, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at hn
  simpa using hn

end SelbergZeta
