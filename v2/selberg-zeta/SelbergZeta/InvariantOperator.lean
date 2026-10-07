import SelbergZeta.InvariantKernel

/-!
Reconstruction of invariant operators from their evaluation at a point,
and the elementary weak-symmetry identity, Selberg (1956), pp. 49-52.
These are algebraic statements. Analytic domains and Haar averaging are separate.
-/

namespace SelbergZeta

variable {G X V : Type*} [Group G] [MulAction G X]

def IsStabilizerCompatible (o : X) (A : (X → V) → V) : Prop :=
  ∀ (g : G), g • o = o → ∀ f, A (fun x ↦ f (g • x)) = A f

theorem invariantOperator_evaluation_compatible (o : X)
    {T : (X → V) → X → V} (hT : IsInvariantOperator (G := G) T) :
    IsStabilizerCompatible (G := G) o (fun f ↦ T f o) := by
  intro g hg f
  simpa only [hg] using hT g f o

theorem functional_transport_independent (o : X) {A : (X → V) → V}
    (hA : IsStabilizerCompatible (G := G) o A) {a b : G} {x : X}
    (ha : a • o = x) (hb : b • o = x) (f : X → V) :
    A (fun y ↦ f (a • y)) = A (fun y ↦ f (b • y)) := by
  have hfix : (b⁻¹ * a) • o = o := by
    rw [mul_smul, ha, ← hb, inv_smul_smul]
  simpa only [mul_smul, smul_inv_smul] using
    hA (b⁻¹ * a) hfix (fun y ↦ f (b • y))

noncomputable def fromBase (o : X) (htrans : ∀ x : X, ∃ g : G, g • o = x) (x : X) : G :=
  Classical.choose (htrans x)

theorem fromBase_spec (o : X) (htrans : ∀ x : X, ∃ g : G, g • o = x) (x : X) :
    fromBase o htrans x • o = x := Classical.choose_spec (htrans x)

noncomputable def operatorFromFunctional (o : X)
    (htrans : ∀ x : X, ∃ g : G, g • o = x) (A : (X → V) → V)
    (f : X → V) (x : X) : V := A (fun y ↦ f (fromBase o htrans x • y))

theorem operatorFromFunctional_invariant (o : X)
    (htrans : ∀ x : X, ∃ g : G, g • o = x) {A : (X → V) → V}
    (hA : IsStabilizerCompatible (G := G) o A) :
    IsInvariantOperator (G := G) (operatorFromFunctional o htrans A) := by
  intro g f x
  have h := functional_transport_independent o hA
    (a := g * fromBase o htrans x) (b := fromBase o htrans (g • x))
    (x := g • x) (by rw [mul_smul, fromBase_spec]) (fromBase_spec o htrans (g • x)) f
  simpa only [operatorFromFunctional, mul_smul] using h

theorem operatorFromFunctional_at_base (o : X)
    (htrans : ∀ x : X, ∃ g : G, g • o = x) {A : (X → V) → V}
    (hA : IsStabilizerCompatible (G := G) o A) (f : X → V) :
    operatorFromFunctional o htrans A f o = A f :=
  hA (fromBase o htrans o) (fromBase_spec o htrans o) f

theorem operatorFromFunctional_evaluation (o : X)
    (htrans : ∀ x : X, ∃ g : G, g • o = x)
    {T : (X → V) → X → V} (hT : IsInvariantOperator (G := G) T) :
    operatorFromFunctional o htrans (fun f ↦ T f o) = T := by
  apply invariantOperator_ext_at_base o htrans
    (operatorFromFunctional_invariant o htrans (invariantOperator_evaluation_compatible o hT)) hT
  exact operatorFromFunctional_at_base o htrans (invariantOperator_evaluation_compatible o hT)

/-- The reconstruction and evaluation operations are mutually inverse. -/
noncomputable def invariantOperatorEquiv (o : X)
    (htrans : ∀ x : X, ∃ g : G, g • o = x) :
    {T : (X → V) → X → V // IsInvariantOperator (G := G) T} ≃
    {A : (X → V) → V // IsStabilizerCompatible (G := G) o A} where
  toFun T := ⟨fun f ↦ T.1 f o, invariantOperator_evaluation_compatible o T.2⟩
  invFun A := ⟨operatorFromFunctional o htrans A.1, operatorFromFunctional_invariant o htrans A.2⟩
  left_inv T := Subtype.ext (operatorFromFunctional_evaluation o htrans T.2)
  right_inv A := Subtype.ext (funext (operatorFromFunctional_at_base o htrans A.2))

theorem invariantOperator_preserves_pointPair {T : (X → V) → X → V}
    (hT : IsInvariantOperator (G := G) T) {k : X → X → V}
    (hk : IsPointPairInvariant (G := G) k) :
    IsPointPairInvariant (G := G) (fun x y ↦ T (fun z ↦ k z y) x) := by
  intro g x y
  change T (fun z ↦ k z (g • y)) (g • x) = T (fun z ↦ k z y) x
  rw [← hT g (fun z ↦ k z (g • y)) x]
  have he : (fun z ↦ k (g • z) (g • y)) = (fun z ↦ k z y) := funext (fun z ↦ hk g z y)
  rw [he]

/-- The point-pair identity from weak symmetry, before any analytic operator argument. -/
theorem invariantKernel_weak_symmetry (μ : X → X)
    (hweak : ∀ x y : X, ∃ g : G, g • x = μ y ∧ g • y = μ x)
    {k : X → X → V} (hk : IsPointPairInvariant (G := G) k) (x y : X) :
    k (μ y) (μ x) = k x y := by
  obtain ⟨g, hx, hy⟩ := hweak x y
  simpa only [hx, hy] using hk g x y

end SelbergZeta
