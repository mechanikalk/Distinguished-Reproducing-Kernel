import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Logic.Equiv.Set
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Transporting an additive group to its encoded points

The group operations live on the image of the encoding. Ambient addition on
the coordinate space plays no role. The finite cardinality construction is
noncomputable and makes no choice of a distinguished coordinate formula.
-/

noncomputable section

namespace CompactDualSpectrum.Transport

variable {A X : Type*} [AddCommGroup A] (f : A → X) (hf : Function.Injective f)

/-- The image group. Install this instance locally to use the transported operations. -/
abbrev law : AddCommGroup (Set.range f) :=
  (Equiv.ofInjective f hf).symm.addCommGroup

/-- The same encoding, bundled as an isomorphism onto its image. -/
def transportEquiv :
    letI := law f hf
    A ≃+ Set.range f :=
  letI := law f hf
  (Equiv.ofInjective f hf).symm.addEquiv.symm

@[simp] theorem transportEquiv_val (a : A) : (transportEquiv f hf a).val = f a := rfl

/-- Addition on encoded inputs is decoding, addition in the source and re-encoding. -/
theorem add_image (x y : Set.range f) :
    letI := law f hf
    let e := transportEquiv f hf
    (x + y).val = f (e.symm x + e.symm y) := rfl

/-- The transported scalar action on any valid encoded input. -/
theorem zsmul_image (k : ℤ) (x : Set.range f) :
    letI := law f hf
    let e := transportEquiv f hf
    (k • x).val = f (k • e.symm x) := rfl

/-- All multiples are preserved, including zero and negative multiples. -/
theorem transported_law :
    letI := law f hf
    let e := transportEquiv f hf
    (∀ a, (e a).val = f a) ∧ e 0 = 0 ∧
      (∀ a b, e (a + b) = e a + e b) ∧ (∀ a, e (-a) = -e a) ∧
      (∀ (k : ℕ) a, e (k • a) = k • e a) ∧ (∀ (k : ℤ) a, e (k • a) = k • e a) := by
  letI := law f hf
  let e := transportEquiv f hf
  exact ⟨transportEquiv_val f hf, map_zero e, map_add e, map_neg e, map_nsmul e, map_zsmul e⟩

/-- Cardinality alone supplies an abstract encoding into a finite set. -/
def embeddingOfCardLE (A X : Type*) [Finite A] [Finite X]
    (h : Nat.card A ≤ Nat.card X) : A ↪ X := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact Classical.choice (Function.Embedding.nonempty_of_card_le h)

theorem exists_image_group [Finite A] [Finite X] (h : Nat.card A ≤ Nat.card X) :
    ∃ (g : A → X) (_ : Function.Injective g) (_ : AddCommGroup (Set.range g)),
      ∃ e : A ≃+ Set.range g, ∀ a, (e a).val = g a := by
  let g := embeddingOfCardLE A X h
  exact ⟨g, g.injective, law g g.injective, transportEquiv g g.injective,
    transportEquiv_val g g.injective⟩

#print axioms add_image
#print axioms zsmul_image
#print axioms transported_law
#print axioms exists_image_group

end CompactDualSpectrum.Transport
