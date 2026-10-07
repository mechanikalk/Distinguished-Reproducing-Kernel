import Mathlib.Algebra.Group.Action.Basic

/-!
Algebraic statements underlying Selberg (1956), section 1, pp. 48-49.
These are statements about actual group actions, without an analytic-kernel interface.
The equivalence between invariant integral operators and invariant kernels is NOT
asserted here: that requires measure-theoretic hypotheses and almost-everywhere care.
-/

namespace SelbergZeta

variable {G X V : Type*} [Group G] [MulAction G X]

/-- Selberg's equation (1.1). -/
def IsPointPairInvariant (k : X → X → V) : Prop :=
  ∀ (g : G) (x y : X), k (g • x) (g • y) = k x y

/-- Rotational symmetry around the chosen base point. -/
def IsStabilizerInvariant (o : X) (f : X → V) : Prop :=
  ∀ (g : G), g • o = o → ∀ x, f (g • x) = f x

theorem invariant_slice (o : X) {k : X → X → V}
    (hk : IsPointPairInvariant (G := G) k) :
    IsStabilizerInvariant (G := G) o (fun x ↦ k x o) := by
  intro g hg x
  simpa only [hg] using hk g x o

/-- The definition by transporting the second point is independent of the transport. -/
theorem transport_independent (o : X) {f : X → V}
    (hf : IsStabilizerInvariant (G := G) o f)
    {a b : G} {y : X} (ha : a • y = o) (hb : b • y = o) (x : X) :
    f (a • x) = f (b • x) := by
  have hfix : (a * b⁻¹) • o = o := by
    rw [← hb, mul_smul, inv_smul_smul, ha, hb]
  simpa only [mul_smul, inv_smul_smul] using hf (a * b⁻¹) hfix (b • x)

/-- A chosen transporter; existence is the explicit transitivity hypothesis. -/
noncomputable def toBase (o : X) (htrans : ∀ y : X, ∃ g : G, g • y = o) (y : X) : G :=
  Classical.choose (htrans y)

theorem toBase_spec (o : X) (htrans : ∀ y : X, ∃ g : G, g • y = o) (y : X) :
    toBase o htrans y • y = o := Classical.choose_spec (htrans y)

noncomputable def kernelFromSlice (o : X)
    (htrans : ∀ y : X, ∃ g : G, g • y = o) (f : X → V) (x y : X) : V :=
  f (toBase o htrans y • x)

theorem kernelFromSlice_invariant (o : X)
    (htrans : ∀ y : X, ∃ g : G, g • y = o) {f : X → V}
    (hf : IsStabilizerInvariant (G := G) o f) :
    IsPointPairInvariant (G := G) (kernelFromSlice o htrans f) := by
  intro g x y
  have h := transport_independent o hf
    (a := toBase o htrans (g • y) * g) (b := toBase o htrans y)
    (y := y) (by simpa only [mul_smul] using toBase_spec o htrans (g • y))
    (toBase_spec o htrans y) x
  simpa only [kernelFromSlice, mul_smul] using h

theorem kernelFromSlice_at_base (o : X)
    (htrans : ∀ y : X, ∃ g : G, g • y = o) {f : X → V}
    (hf : IsStabilizerInvariant (G := G) o f) (x : X) :
    kernelFromSlice o htrans f x o = f x :=
  hf (toBase o htrans o) (toBase_spec o htrans o) x

theorem kernelFromSlice_slice (o : X)
    (htrans : ∀ y : X, ∃ g : G, g • y = o) {k : X → X → V}
    (hk : IsPointPairInvariant (G := G) k) (x y : X) :
    kernelFromSlice o htrans (fun z ↦ k z o) x y = k x y := by
  simpa only [kernelFromSlice, toBase_spec] using hk (toBase o htrans y) x y

/-- The precise bijection asserted on p. 48. -/
noncomputable def invariantKernelEquiv (o : X)
    (htrans : ∀ y : X, ∃ g : G, g • y = o) :
    {k : X → X → V // IsPointPairInvariant (G := G) k} ≃
    {f : X → V // IsStabilizerInvariant (G := G) o f} where
  toFun k := ⟨fun x ↦ k.1 x o, invariant_slice o k.2⟩
  invFun f := ⟨kernelFromSlice o htrans f.1, kernelFromSlice_invariant o htrans f.2⟩
  left_inv k := by
    apply Subtype.ext
    funext x y
    exact kernelFromSlice_slice o htrans k.2 x y
  right_inv f := by
    apply Subtype.ext
    funext x
    exact kernelFromSlice_at_base o htrans f.2 x

/-- Pullback equivariance for an operator on scalar-valued functions. -/
def IsInvariantOperator (T : (X → V) → X → V) : Prop :=
  ∀ (g : G) (f : X → V) (x : X), T (fun y ↦ f (g • y)) x = T f (g • x)

/-- An invariant operator is determined by its action at one point (p. 49). -/
theorem invariantOperator_ext_at_base (o : X)
    (htrans : ∀ x : X, ∃ g : G, g • o = x)
    {T U : (X → V) → X → V}
    (hT : IsInvariantOperator (G := G) T) (hU : IsInvariantOperator (G := G) U)
    (hbase : ∀ f, T f o = U f o) : T = U := by
  funext f x
  obtain ⟨g, hg⟩ := htrans x
  rw [← hg, ← hT g f o, ← hU g f o]
  exact hbase _

/-- An invariant operator preserves rotational symmetry (p. 49). -/
theorem invariantOperator_preserves_stabilizer (o : X) {T : (X → V) → X → V}
    (hT : IsInvariantOperator (G := G) T) {f : X → V}
    (hf : IsStabilizerInvariant (G := G) o f) :
    IsStabilizerInvariant (G := G) o (T f) := by
  intro g hg x
  rw [← hT g f x, show (fun y ↦ f (g • y)) = f by funext y; exact hf g hg y]

end SelbergZeta
